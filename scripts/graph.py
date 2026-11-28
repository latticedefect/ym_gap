#!/usr/bin/env python3
"""scripts/graph.py — regenerate dag/ from the compiled project.

    python3 scripts/graph.py            # read the environment with Lean, then write dag/
    python3 scripts/graph.py --derive   # only recompute dag/ from the last Lean reading

The Lean reading is scripts/graph_body.lean, run on every module of YMGap/ with `lake env lean` (one file; no
`lake build`). Every module needs a compiled output in .lake/build/lib/lean/YMGap/; a module without one is
reported and the run stops (compile it alone with `lake env lean -o .lake/build/lib/lean/YMGap/<M>.olean
YMGap/<M>.lean`).

It writes ROUTES.md, INVENTORY.md, THEOREMS.md, graph.jsonl and statements.jsonl. Nothing in dag/ is written by
hand except dag/README.md. Status (proved, open, hypothesis) is computed from the kernel environment: no status is
ever typed in. The one hand-written input is AREAS below (which area each module is filed under); titles, sizes
and imports are read from the source text of YMGap/.
"""
import collections
import datetime
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DAG = ROOT / "dag"
WORK = ROOT / ".lake" / "ymgap_graph"
TERMINAL = "YangMills.JointExistenceWithGap"
EXISTENCE = "YangMills.JointExistence"
LEVEL_MODULES = ["YMGap.ReferenceLevel", "YMGap.LevelLatticeTransfer", "YMGap.LevelEntropy"]
# the level of a quaternion order (11, 167) is not a level of the hierarchy: keep its theorems out of "The levels"
NOT_HIERARCHY_LEVELS = ["YMGap.LatticeClasses", "YMGap.ClassField", "YMGap.PolyakovClasses", "YMGap.TwoPlaces"]

# The areas: every module of YMGap/ is filed under one. This table is the only hand-written input of dag/; the
# pages say which modules it misses ("Unfiled") and which names in it have no file. A new module gets its line here
# in the commit that adds it.
AREAS = [
    ("statement", "The statement: the mass gap on the public specification, and the open statement",
     "MassGap PhaseUniqueness Challenge CubeSkeleton ProofPath FoldReading CentrelessGroup CentrelessDoors G2Group SU3Group SU3Connected"),
    ("reduction", "The reduction: from the terminal to named inputs, on the public axioms",
     "GapSupport EnergyGap Reduction Boost LorentzGap EuclideanGap ComplexTime ZeroMomentumGap"),
    ("construction", "On the submission's construction: the one-scale inequality and its forms",
     "ConstructedVectors ConstructedTransfer ConstructedPhases ClusterWindows BlockContraction LatticeContraction SmearedVectors "
     "TheirTheorem SecondDifference PhaseGap LogConvexGap WindowGap WordDecay LossContraction TowerPullback ScaledPullback OpeningWord KreinPencil FormCertificate PencilCertificate ParitySwap OddFromEven ThreeMirrors DiagonalPositivity CubeChessboard CubeSchwarz CubeCluster CubeGap GoldenCubeGap MixedToSelected GroundCube CubeSector CubeLattice CubeBridge CubeTransfer CubeTransferQuad CubeAction CubeInvariance CubeVacuum CubePlaquettes CubeChessSym CubeSlab CubeOrbitSlab CubeStem CubeDefect CubeTwistTrace CubeA1g CubeA1gFull CubeA1gDefect CubeA1gBraid CubeA1gPointwise CubeA1gLevels CubeA1gMixing CubeA1gTwistRatio CubeA1gCount CubeA1gFcc CubeA1gTouch E8Touch PlaquetteLevels ErgoStiffness StiffnessPair StiffnessConnected RungStiffness GaussStiffness OneLoopStiffness OneLoopShells ShellDrop DeepColour LevelsBelow LevelChain ChainStep NoLongRange LeeYangBase ReplicaArea HeckeStep GapCertificate"),
    ("levels", "The levels: the submission's renormalisation group, level by level",
     "ReferenceLevel LevelLatticeTransfer LevelEntropy ReferenceCoupling ProjectedLocality LevelRoute RicciFlow TwoScales RicciScaling MarkedLog MarkedLogN MomentCumulant QuietReadout LevelSpacing LevelLocality TwoStageDescent StepLocality"),
    ("lattice-law", "Wilson's lattice law: loops, symmetries, reflection positivity",
     "WilsonLoop WilsonLaw ZeroCoupling ReflectionPositivity TimeReflection LinkClasses ReflectionSplit HalfEnergy "
     "Translation KreinSquares CenterSymmetry TwistedTrace FluxSectors TomboulisYaffe SheetStiffness SpinWilson ThermalPurity LatticeBridge ReflectionSchwarz WilsonDoubling VortexMerge VortexChain KanazawaTheorem2 KanazawaEndgame PinnedStiffness TwistRatio CornerTwist TwistCalculus TwoAxis CommutatorForm FourthWard CommutatorBound TwoSidedWard MixedWard CurrentMoment MixedObservable FamilyContraction RemainderBound PairTrade ModeGain StiffnessDoor StiffnessIteration ReferenceStiffness MixingExponent FluxSplit SplitDoor VortexDecay WilsonAreaLaw VortexPlane VortexSquare TorusTwist VortexLetter VortexBlock FluxTelescope JointFlux SheetKernel SheetPurity SheetArea SheetColour TwistFano TwistMirror SheetDoor BoxFromDirections DirectionalStart FamilyDoubling FluxCost StartExact WilsonSelection RectangleSpans CoarseSpans CoarseFano ClosedSeven SevenTerm LinkFusion LinkAdjoint PlaquetteNeighbour SphereFusion SphereRun SphereCerts SphereValue SphereOrient SevenNonzero SevenUniform SevenTree SevenOpt ClosedEight SevenClosedTail ClosedNine SevenNine CellStiffDeriv"),
    ("strong-coupling", "Strong coupling: clustering, the infinite-volume limit and its gap at small β",
     "HankelLattice HankelGap ChannelGap Replica Activity ClusterBound Clustering PlaquetteCount TimeClustering "
     "SlabClustering SpectralGap HankelLimit VolumeComparison BoxPotential BoxEmbedding InfiniteVolume LimitGap "
     "MomentOperator ChannelOperator PlaquetteActivity PlaquetteWeightClustering StrongConfinement StrongWitness StrongArea StrongAnimals StrongDefect StiffLift StrongThermal StrongRange FlipContraction WilsonFlip"),
    ("transfer-kernel", "The submission's transfer kernel on a time slice: Gauss's law, the letter, the first two eigenvalues",
     "SliceGaussLaw SliceGap SliceDoubling LatticeLetter PlaquetteLetter UnitaryCommutant SpecialUnitary ConjCommutant "
     "PlaquetteDecay LetterCoupling LetterFlip TensorContraction KineticDoeblin SliceTensor KineticSlice LinkCount "
     "FirstEigenvalue EigenRatio PositiveEigenfunction FiniteVolumeGap RepLetter ChargeConjugation PlaquetteCell "
     "WordHolonomy SpatialFirstOrder SpatialCluster SpatialClosedSet SpatialSum FirstFlip EigenFloor CoarseLoopPairs HalfStepPairs "
     "ProjectedAreas"),
    ("trace", "The trace route: doubling (two and any number of directions), concentration, the holonomy trace",
     "TraceDoubling TraceConcentration HolonomyTrace HolonomyLevels ThermalContraction ThermalWiring TorusTwoD HierarchicalMK ThermalStart TorusSymmetry BondMoving VacuumExponent WindingCopies TraceFamily TraceCountable "
     "TraceDoublingFour EvenOddTrace OpeningTrace OpeningTraceWilson TimeDefectRoute TransferTrace BrickPairs SlabPairs "
     "ChessThermal ChessRoute CubicChess BlockPeriod PointBound ChessBound PeriodRate PeriodRateConnected DoorWiring LevelCount CompressionDoor StrongSlice VitaliDoor TrajectoryDoor HalfPeriodDoor FoldTrajectory FoldCycle FoldBlock GoldenClosure TimeCompression HolographicGrowth FoldTerminal HoloCoupling RatioCompressionDoor HodgeIndex ConfinedTrace SpaceTick TorusLeaf TorusLattice TorusExtension TorusStartConst PenaltyOne BoxWinding TorusWinding FactorChange TorusFactor BoxDoor "
     "OpeningGrowth OpeningSize InertiaFlow ResonanceDoor SectorResonance KerrOrbits SurfaceGravity BlockRoute SpectralTriple TripleRatio TripleJoin "
     "TraceLadder CubicClock CubicRoute Z2Poisson Z2Torus Z2Count Z2Vacua Z2Animals Z2Peierls Z2Gauge ZNDuality TwoComponent BlockProduct ConnectedStart PeriodRateRefuted TwistKept Z2FluxFano TwistProduct ClosedGas ClosedGasReady TorusCover TorusPoly TorusClusters ClusterReach DualStart SectorBridge SectorSum SectorKernel SectorBrick SlabTwist SectorRatio SectorChess QuarterTwist SectorStart SectorProduct SectorFourier FluxDefect SectorTorus SectorCycles SectorCyclesQ SectorProductQ DualCyclesQ WilsonVillain DiagonalBisector BisectorWick GoldenDescent SignedGas SignedGasReady QGas SmallExactQ SmallExact SignedTail TimeCoverPoly TimeCoverClusters TimeCover TimeCoverQ CycleCount CycleCountQ CycleDefect CycleDoor CycleDoorQ BlockSimple SO3Defect StiffnessTimeQ HierarchicalDoor HeatDescent HeatGain HeatSlope HeatJacobi HeatImages HeatTiltAway HeatTiltBound HeatGainEx HeatMeasure HeatFamily MixCount ModelRate FlatCode SO3Lift"),
    ("blocks", "Blocks and lattice classes: the half-step, E₈ and the walk on classes",
     "HalfBlock HalfBlockKernel HalfStepKernel E8Block NormTwo HalfStep HalfStepNoise HalfStepHaar WalkEntropy LatticeClasses "
     "ClassField ClassSplit PolyakovClasses LinkHolonomy TwoPlaces ClassClock Level23 ClassHolonomy HolonomyLetter ClassDefect WordHalfStep "
     "Flip167 Level167Curves Ramanujan167a Ramanujan167b ClassCount QuaternionLadder BlockAndCurve "
     "HurwitzOrder FrobeniusPoints GoldenCurve HalfStepLetters HalfStepOperators "
     "GoldenJacobian SupersingularCounts HalfStepClock ZeroPair TwoThreads E8Names LatticePlaquettes E8SquaresKernel1 E8SquaresKernel2 E8SquaresKernel3 E8Squares E8Paths H4Fold ColourClasses IcosianOperators IcosianBaseChange IcosianTower RicciClip RicciClassDoor IcosianLadder IcosianEveryLevel PetrieRings SheetBit BraidLadder BraidTime TriangleLattice TriangleHodge PlaquetteAngle GolayCode GolayQR GolayOctads GolayTuryn ThetaBrandt23 Wilton23 CMReduction23 CellCode LetterBits E8Matrices E8ColourMatch CodeLevels"),
    ("thesis", "Thesis mechanisms carried to this pin: the golden tree, the pencil, the ladder, the flip",
     "GoldenTree GoldenArithmetic PrimeTrees PlaquetteTree WilsonPencil WilsonBessel LadderGap HorizonFlip "
     "HagedornGibbsBias LadderBridge WickAngle ErgoHecke KerrNewmanHecke ZeroRung MyersPerryHecke"),
    ("gaussian-block-spin", "Bałaban's Gaussian block-spin algebra, vendored from 4D_Wilson_Loop_RG (CC0): the Gaussian integral, the block kernel and its convolution, the coefficients, the effective form, Wick",
     "GbsGaussianIntegral GbsKernel GbsConvolution GbsCoefficients GbsEffectiveForm GbsWick"),
]


def modules():
    return sorted(p.stem for p in (ROOT / "YMGap").glob("*.lean"))


def run_lean():
    WORK.mkdir(parents=True, exist_ok=True)
    mods = modules()
    missing = [m for m in mods if not (ROOT / ".lake/build/lib/lean/YMGap" / f"{m}.olean").exists()]
    if missing:
        sys.exit("no compiled output for: " + ", ".join(missing))
    body = (ROOT / "scripts/graph_body.lean").read_text()
    (WORK / "G.lean").write_text("".join(f"import YMGap.{m}\n" for m in mods) + "\n" + body)
    env = dict(os.environ,
               YMGAP_OUT_THEOREMS=str(WORK / "theorems.jsonl"),
               YMGAP_OUT_STATEMENTS=str(WORK / "statements.jsonl"))
    r = subprocess.run(["lake", "env", "lean", str(WORK / "G.lean")], cwd=ROOT, env=env,
                       capture_output=True, text=True)
    sys.stdout.write(r.stdout[-3000:])
    sys.stderr.write(r.stderr[-3000:])
    if r.returncode != 0:
        sys.exit("the Lean reading failed")


def load(path):
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()]


def source_info():
    """Per module of YMGap/, read from the source text: title (first heading of the module docstring), lines,
    imports. And the set of modules the root file YMGap.lean imports."""
    info = {}
    for p in sorted((ROOT / "YMGap").glob("*.lean")):
        txt = p.read_text()
        m = re.search(r"/-!\s*\n?#\s+(.+)", txt)
        title = m.group(1).strip() if m else ""
        title = re.sub(r"\s*\((?:\d{4}-\d{2}-\d{2})[^)]*\)\s*$", "", title)      # the date in the heading
        title = re.sub(r"^`[A-Za-z0-9]+`\s+—\s+", "", title)                    # a repeated module name
        imps = re.findall(r"^import (\S+)", txt, re.M)
        info["YMGap." + p.stem] = {
            "title": title, "lines": txt.count("\n") + 1,
            "ours": [i for i in imps if i.startswith("YMGap.")],
            "theirs": sorted(i for i in imps if not i.startswith("YMGap.") and not i.startswith("Mathlib")),
            "mathlib": any(i.startswith("Mathlib") for i in imps)}
    root = set(re.findall(r"^import (YMGap\.\S+)", (ROOT / "YMGap.lean").read_text(), re.M))
    return info, root


def areas(mods):
    """module -> area key; the list of unfiled modules; the list of names in AREAS with no file."""
    area_of, ghosts = {}, []
    for key, _, names in AREAS:
        for n in names.split():
            m = "YMGap." + n
            if m in mods:
                area_of[m] = key
            else:
                ghosts.append(n)
    return area_of, sorted(m for m in mods if m not in area_of), ghosts


def short(name):
    return name[len("YangMills."):] if name.startswith("YangMills.") else name


def first_sentence(doc):
    d = re.sub(r"\s+", " ", doc.replace("**", "")).strip()
    m = re.search(r"(.+?[.:])(\s|$)", d)
    s = m.group(1) if m else d
    return s if len(s) <= 260 else s[:257] + "…"


def derive():
    thms = load(WORK / "theorems.jsonl")
    stmts = {s["name"]: s for s in load(WORK / "statements.jsonl")}
    closed = {n for n, s in stmts.items() if s["arity"] == 0}

    # edges between closed statements, each carried by a theorem
    edges = []        # (src, dst, theorem, with: other closed hypotheses, reaches_sorry)
    proofs = collections.defaultdict(list)   # statement -> theorems that prove it with no hypothesis
    equivs = []       # (a, b, theorem)
    for t in thms:
        srcs = sorted(set(t["hyp_heads"]) & closed | set(t["hyp_stmts"]) & closed)
        if t["iff"]:
            l, r = t["iff_left"], t["iff_right"]
            if l in closed and r in closed and not srcs:
                equivs.append((l, r, t["name"]))
                edges.append((l, r, t["name"], [], t["reaches_sorry"]))
                edges.append((r, l, t["name"], [], t["reaches_sorry"]))
            elif not srcs:
                # A ↔ B ∧ C and the like: the headed side implies each other statement, and they jointly imply it
                head = l if l in closed else (r if r in closed else None)
                others = sorted(set(t["concl_stmts"]) & closed - {head})
                if head and others:
                    for o in others:
                        edges.append((head, o, t["name"], [], t["reaches_sorry"]))
                        edges.append((o, head, t["name"], [x for x in others if x != o], t["reaches_sorry"]))
            continue
        dst = t["concl_head"]
        if dst not in closed:
            continue
        if srcs:
            for s in srcs:
                edges.append((s, dst, t["name"], [x for x in srcs if x != s], t["reaches_sorry"]))
        elif not t["hyps"]:
            proofs[dst].append(t)

    def status(n):
        ps = proofs.get(n, [])
        if any(not p["reaches_sorry"] for p in ps):
            return "proved"
        if any(p["sorry"] for p in ps):
            return "open: the sorry"
        if ps:
            return "from the sorry"
        if any(e[0] == n for e in edges) or any(n in t["hyp_stmts"] for t in thms):
            return "hypothesis"
        return "defined"

    # shortest route to the terminal (a joint edge needs its other hypotheses; they are listed, not resolved)
    route = {TERMINAL: []}
    frontier = [TERMINAL]
    while frontier:
        nxt = []
        for d in frontier:
            for (s, dd, th, w, rs) in edges:
                if dd == d and s not in route:
                    route[s] = [(th, d, w)] + route[d]
                    nxt.append(s)
        frontier = nxt

    # equivalence classes
    parent = {n: n for n in closed}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b, _ in equivs:
        parent[find(a)] = find(b)
    classes = collections.defaultdict(list)
    for n in closed:
        classes[find(n)].append(n)
    classes = [sorted(v) for v in classes.values() if len(v) > 1]

    # what the routes use: the doors (theorems that conclude the terminal) and every theorem a door's proof reaches
    deps = {t["name"]: t["deps"] for t in thms}
    doors = [t for t in thms if t["concl_head"] == TERMINAL]
    on_route, stack = set(), [d["name"] for d in doors]
    while stack:
        x = stack.pop()
        if x not in on_route:
            on_route.add(x)
            stack += deps.get(x, [])
    users = collections.Counter(d for t in thms for d in t["deps"])     # how many theorems of YMGap/ use it
    info, root_imports = source_info()
    mods = sorted(info)
    area_of, unfiled, ghosts = areas(set(mods))
    by_module = collections.defaultdict(list)
    for t in thms:
        by_module[t["module"]].append(t)
    not_compiled = [m for m in mods if m not in by_module]

    def mod_counts(m):
        ts = by_module.get(m, [])
        return (len(ts), sum(1 for t in ts if t["name"] in on_route),
                sum(1 for t in ts if users[t["name"]] == 0 and t["name"] not in on_route))

    area_list = [(k, title, [m for m in mods if area_of.get(m) == k]) for k, title, _ in AREAS]
    if unfiled:
        area_list.append(("unfiled", "Unfiled: modules with no area in scripts/graph.py", unfiled))

    DAG.mkdir(exist_ok=True)
    (DAG / "graph.jsonl").write_text("".join(json.dumps(t, ensure_ascii=False) + "\n" for t in thms))
    out = []
    for n in sorted(stmts):
        s = dict(stmts[n])
        if n in closed:
            s["status"] = status(n)
            s["proved_by"] = [p["name"] for p in proofs.get(n, [])]
            s["implies"] = [{"to": d, "by": th, "with": w} for (a, d, th, w, _) in edges if a == n]
            s["implied_by"] = [{"from": a, "by": th, "with": w} for (a, d, th, w, _) in edges if d == n]
            s["route"] = [{"by": th, "to": d, "with": w} for (th, d, w) in route.get(n, [])] if n in route else None
        out.append(s)
    (DAG / "statements.jsonl").write_text("".join(json.dumps(s, ensure_ascii=False) + "\n" for s in out))

    # ---------------------------------------------------------------- ROUTES.md
    today = datetime.date.today().isoformat()
    L = []
    L.append("# ROUTES — the statements of ym_gap and how they reach the terminal")
    L.append("")
    L.append(f"Generated by `scripts/graph.py` on {today} from the compiled project. Do not edit; regenerate.")
    L.append("")
    nsorry = [t["name"] for t in thms if t["sorry"]]
    L.append(f"- {len(thms)} theorems in {len(set(t['module'] for t in thms))} modules of `YMGap/`; "
             f"{len(closed)} closed statements; {len(stmts) - len(closed)} predicates.")
    L.append(f"- Theorems whose own proof is `sorry`: {', '.join('`' + short(x) + '`' for x in nsorry) or 'none'}.")
    L.append(f"- Terminal: `{short(TERMINAL)}` ({status(TERMINAL)}).")
    n_route_mods = sum(1 for m in mods if mod_counts(m)[1])
    L.append(f"- {len(doors)} theorems conclude the terminal (the doors). Their proofs use {len(on_route)} of the "
             f"{len(thms)} theorems, in {n_route_mods} of the {len(mods)} modules. The other "
             f"{len(mods) - n_route_mods} modules are proved and on no route: see the last section, "
             "`INVENTORY.md` (modules by area) and `THEOREMS.md` (every theorem).")
    L.append("")
    L.append("Status is computed: **proved** = some theorem proves the statement with no hypothesis and reaches no "
             "`sorry`; **open: the sorry** = its only proof is a `sorry`; **from the sorry** = proved from the open "
             "statement; **hypothesis** = never proved here, used as a hypothesis; **defined** = stated and not used.")
    L.append("")
    L.append("## Closed statements that reach the terminal")
    L.append("")
    L.append("| statement | module | status | route to the terminal |")
    L.append("|---|---|---|---|")
    reach = sorted((n for n in closed if n in route and n != TERMINAL), key=lambda n: (len(route[n]), n))
    for n in reach:
        steps = []
        for (th, d, w) in route[n]:
            extra = (" with " + ", ".join("`" + short(x) + "`" for x in w)) if w else ""
            steps.append(f"`{short(th)}`{extra} → `{short(d)}`")
        L.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {status(n)} | {'; '.join(steps)} |")
    L.append("")
    L.append("## The doors")
    L.append("")
    L.append("Every theorem whose conclusion is the terminal, with the closed statements it assumes and the axioms "
             "the kernel reports for it (`#print axioms`). A door with no hypothesis and `sorryAx` is the open "
             "statement's own file.")
    L.append("")
    L.append("| door | module | assumes | axioms |")
    L.append("|---|---|---|---|")
    for t in sorted(doors, key=lambda t: (len(t["hyp_heads"]), t["name"])):
        hy = ", ".join("`" + short(x) + "`" for x in sorted(set(t["hyp_heads"]) & closed)) or "—"
        ax = ", ".join("`" + a + "`" for a in (t["axioms"] or [])) or "not read"
        L.append(f"| `{short(t['name'])}` | `{t['module']}` | {hy} | {ax} |")
    L.append("")
    L.append("## The graph")
    L.append("")
    L.append("Closed statements that reach the terminal. An arrow is a theorem of the project. Dashed: the theorem "
             "needs a second hypothesis as well.")
    L.append("")
    L.append("```mermaid")
    L.append("graph TD")
    ids = {}

    def nid(n):
        if n not in ids:
            ids[n] = "n" + str(len(ids))
        return ids[n]

    shown = set(reach) | {TERMINAL}

    def family(n):
        m = stmts[n]["module"]
        if n == TERMINAL:
            return None
        if m in LEVEL_MODULES:
            return "levels: the submission's hierarchy, level by level"
        if m in ("YMGap.Reduction", "YMGap.EuclideanGap", "YMGap.ConstructedVectors", "YMGap.ConstructedPhases"):
            return "inputs: the first reduction"
        return "limit: one statement about the limit, in its forms"

    fams = collections.defaultdict(list)
    for n in sorted(shown):
        fams[family(n)].append(n)
    for k, fam in enumerate(sorted(f for f in fams if f)):
        L.append(f'  subgraph g{k}["{fam}"]')
        for n in fams[fam]:
            st = status(n)
            cls = {"proved": "proved", "open: the sorry": "open", "from the sorry": "fromsorry",
                   "hypothesis": "hyp", "defined": "hyp"}[st]
            L.append(f'    {nid(n)}["{short(n)}"]:::{cls}')
        L.append("  end")
    L.append(f'  {nid(TERMINAL)}(["{short(TERMINAL)}"]):::fromsorry')
    seen_e = set()
    for (s, d, th, w, rs) in edges:
        if s in shown and d in shown and (s, d) not in seen_e:
            seen_e.add((s, d))
            arrow = "-.->" if w else "-->"
            L.append(f"  {nid(s)} {arrow} {nid(d)}")
    L.append("  classDef proved fill:#d9f2d9,stroke:#2e7d32,color:#111;")
    L.append("  classDef open fill:#ffd6d6,stroke:#c62828,color:#111;")
    L.append("  classDef fromsorry fill:#ffe9c7,stroke:#ef6c00,color:#111;")
    L.append("  classDef hyp fill:#eeeeee,stroke:#616161,color:#111;")
    L.append("```")
    L.append("")
    L.append("Green: proved. Red: the project's `sorry`. Orange: proved from the `sorry`. Grey: a hypothesis, never "
             "proved here.")
    L.append("")
    L.append("## Equivalences between closed statements")
    L.append("")
    if equivs:
        for a, b, th in sorted(equivs):
            L.append(f"- `{short(a)}` ↔ `{short(b)}` (`{short(th)}`)")
    else:
        L.append("None.")
    L.append("")
    L.append("## Which statement gives which (predicates included)")
    L.append("")
    L.append("Every pair `A ⟹ B` for which some theorem has a hypothesis headed by the statement `A` and a "
             "conclusion headed by the statement `B` (`A ⟺ B` when the theorem is an equivalence). Up to three "
             "theorems are named for each pair.")
    L.append("")
    L.append("| from | to | by |")
    L.append("|---|---|---|")
    pair = collections.defaultdict(list)
    for t in thms:
        if t["iff"]:
            l, r = t["iff_left"], t["iff_right"]
            if l and r:
                pair[(l, "⟺", r)].append(t["name"])
            continue
        d = t["concl_head"]
        if not d:
            continue
        for h in t["hyp_heads"]:
            if h != d:
                pair[(h, "⟹", d)].append(t["name"])
    for (a_, op, d) in sorted(pair, key=lambda k: (short(k[0]), short(k[2]))):
        names = pair[(a_, op, d)]
        more = f" (+{len(names) - 3})" if len(names) > 3 else ""
        L.append(f"| `{short(a_)}` | {op} `{short(d)}` | "
                 + ", ".join("`" + short(x) + "`" for x in names[:3]) + more + " |")
    L.append("")
    L.append("## Every closed statement")
    L.append("")
    L.append("| statement | module | status | proved by | what it says |")
    L.append("|---|---|---|---|---|")
    for n in sorted(closed, key=lambda n: (stmts[n]["module"], n)):
        pb = ", ".join("`" + short(p["name"]) + "`" for p in proofs.get(n, [])) or "—"
        L.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {status(n)} | {pb} | "
                 f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    L.append("")
    L.append("## The levels")
    L.append("")
    L.append("Statements and theorems of the modules that work level by level in the submission's hierarchy "
             f"({', '.join('`' + m + '`' for m in LEVEL_MODULES)}), and every theorem elsewhere whose name contains "
             "`level` or `Level`.")
    L.append("")
    L.append("| statement | arity | status | what it says |")
    L.append("|---|---|---|---|")
    for n in sorted(stmts):
        if stmts[n]["module"] in LEVEL_MODULES:
            st = status(n) if n in closed else "predicate"
            L.append(f"| `{short(n)}` | {stmts[n]['arity']} | {st} | "
                     f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    L.append("")
    lv = [t for t in thms if t["module"] in LEVEL_MODULES
          or (t["module"] not in NOT_HIERARCHY_LEVELS and re.search(r"[lL]evel", t["name"].split(".")[-1]))]
    L.append(f"{len(lv)} theorems. Those that conclude a statement:")
    L.append("")
    for t in lv:
        tgt = t["concl_head"] or (t["iff_left"] if t["iff"] else None)
        if tgt:
            hy = ", ".join("`" + short(x) + "`" for x in sorted(set(t["hyp_heads"]))) or "no statement hypothesis"
            L.append(f"- `{short(t['name'])}` (`{t['module']}`): {hy} ⟹ `{short(tgt)}`"
                     + (" (iff)" if t["iff"] else ""))
    L.append("")
    L.append("## Proved, on no route to the terminal")
    L.append("")
    L.append("Modules none of whose theorems is used by a door. Each is proved (no `sorry`) and stands by itself: "
             "an identity, an inequality, or a result about the lattice law that no theorem of this project yet "
             "carries to the terminal. *End results* are its theorems that no other theorem of `YMGap/` uses. "
             "Every theorem, with its conclusion, is in `THEOREMS.md`.")
    L.append("")
    for key, title, ms in area_list:
        off = [m for m in ms if mod_counts(m)[1] == 0 and m in by_module]
        if not off:
            continue
        on = len([m for m in ms if mod_counts(m)[1]])
        L.append(f"### {title}")
        L.append("")
        if on:
            L.append(f"{on} other module{'s' if on != 1 else ''} of this area {'are' if on != 1 else 'is'} on a route.")
            L.append("")
        L.append("| module | what it is | theorems | end results | builds on |")
        L.append("|---|---|---|---|---|")
        for m in off:
            n, _, ends = mod_counts(m)
            on_what = ", ".join("`" + i[len("YMGap."):] + "`" for i in info[m]["ours"]) or \
                ", ".join("`" + i + "`" for i in info[m]["theirs"]) or "Mathlib"
            L.append(f"| `{m[len('YMGap.'):]}` | {info[m]['title'].replace('|', '¦')} | {n} | {ends} | {on_what} |")
        L.append("")
    (DAG / "ROUTES.md").write_text("\n".join(L) + "\n")

    # ---------------------------------------------------------------- THEOREMS.md
    Th = ["# THEOREMS — every theorem of ym_gap, by area and module", "",
          f"Generated by `scripts/graph.py` on {today}. Do not edit; regenerate.", "",
          f"{len(thms)} theorems. The conclusion is as Lean prints it, cut at 230 characters. *hyps* counts the "
          "explicit hypotheses. *use*: **route** = a door's proof uses it; **end** = no theorem of `YMGap/` uses "
          "it (an end result); blank = used inside the project, by no door.", ""]
    for key, title, ms in area_list:
        Th.append(f"## {title}")
        Th.append("")
        for m in ms:
            ts = by_module.get(m, [])
            n, r, ends = mod_counts(m)
            Th.append(f"### `{m}` — {info[m]['title']}")
            Th.append("")
            Th.append(f"{n} theorems, {r} on a route, {ends} end results.")
            Th.append("")
            if not ts:
                continue
            Th.append("| theorem | hyps | use | conclusion |")
            Th.append("|---|---|---|---|")
            for t in ts:
                c = re.sub(r"\s+", " ", t["concl"]).replace("|", "¦")
                c = c if len(c) <= 230 else c[:227] + "…"
                use = "route" if t["name"] in on_route else ("end" if users[t["name"]] == 0 else "")
                if t["sorry"]:
                    use = "**sorry**"
                Th.append(f"| `{short(t['name'])}` | {len(t['hyps'])} | {use} | `{c}` |")
            Th.append("")
    (DAG / "THEOREMS.md").write_text("\n".join(Th) + "\n")

    # ---------------------------------------------------------------- INVENTORY.md
    by_mod = collections.defaultdict(lambda: {"thm": 0, "sorry": 0, "closed": 0, "pred": 0})
    for t in thms:
        by_mod[t["module"]]["thm"] += 1
        by_mod[t["module"]]["sorry"] += 1 if t["sorry"] else 0
    for n, s in stmts.items():
        by_mod[s["module"]]["closed" if s["arity"] == 0 else "pred"] += 1
    I = ["# INVENTORY — the modules of ym_gap", "",
         f"Generated by `scripts/graph.py` on {today}. Do not edit; regenerate.", "",
         f"{len(mods)} modules in `YMGap/`, {sum(info[m]['lines'] for m in mods)} lines, {len(thms)} theorems, "
         f"{sum(1 for t in thms if t['sorry'])} `sorry`. Areas are assigned in `scripts/graph.py` (`AREAS`); "
         "everything else on this page is read from the compiled project and the source text.", "",
         "*on a route* = theorems a door's proof uses; *end results* = theorems no other theorem of `YMGap/` uses "
         "and no door uses; *statements* = closed statements + predicates defined in the module; *builds on* = "
         "the modules it imports (`YMGap/` first; otherwise the submission's or the vendored files; otherwise "
         "Mathlib alone).", "",
         "## Checks", ""]
    outside = [m for m in mods if m not in root_imports]
    I.append("- Not imported by the root `YMGap.lean` (outside the default target): "
             + (", ".join("`" + m + "`" for m in outside) or "none") + ".")
    I.append("- With a `sorry`: " + (", ".join("`" + m + "`" for m in mods if by_mod[m]["sorry"]) or "none") + ".")
    I.append("- No area in `scripts/graph.py`: " + (", ".join("`" + m + "`" for m in unfiled) or "none") + ".")
    I.append("- Named in `AREAS` with no file: " + (", ".join("`" + g + "`" for g in ghosts) or "none") + ".")
    I.append("- In `YMGap/` and absent from the last Lean reading (not compiled): "
             + (", ".join("`" + m + "`" for m in not_compiled) or "none") + ".")
    I.append("")
    for key, title, ms in area_list:
        tot = [mod_counts(m) for m in ms]
        I.append(f"## {title}")
        I.append("")
        I.append(f"{len(ms)} modules, {sum(t[0] for t in tot)} theorems, {sum(t[1] for t in tot)} on a route.")
        I.append("")
        I.append("| module | what it is | lines | theorems | on a route | end results | statements | builds on |")
        I.append("|---|---|---|---|---|---|---|---|")
        for m in ms:
            n, r, ends = mod_counts(m)
            b = by_mod[m]
            on_what = ", ".join("`" + i[len("YMGap."):] + "`" for i in info[m]["ours"]) or \
                ", ".join("`" + i + "`" for i in info[m]["theirs"]) or "Mathlib"
            stm = f"{b['closed']} + {b['pred']}" if b["closed"] or b["pred"] else "—"
            sor = " (**sorry**)" if b["sorry"] else ""
            I.append(f"| `{m[len('YMGap.'):]}`{sor} | {info[m]['title'].replace('|', '¦')} | {info[m]['lines']} | "
                     f"{n} | {r or '—'} | {ends} | {stm} | {on_what} |")
        I.append("")
    I.append("## Predicates (statements with parameters)")
    I.append("")
    I.append("| predicate | module | arity | what it says |")
    I.append("|---|---|---|---|")
    for n in sorted(stmts, key=lambda n: (stmts[n]["module"], n)):
        if n not in closed:
            I.append(f"| `{short(n)}` | `{stmts[n]['module']}` | {stmts[n]['arity']} | "
                     f"{first_sentence(stmts[n]['doc']).replace('|', '¦')} |")
    I.append("")
    (DAG / "INVENTORY.md").write_text("\n".join(I) + "\n")
    print(f"dag/: {len(thms)} theorems, {len(closed)} closed statements, {len(stmts) - len(closed)} predicates, "
          f"{len(edges)} edges, {len(reach)} statements reach the terminal")


if __name__ == "__main__":
    if "--derive" not in sys.argv:
        run_lean()
    derive()
