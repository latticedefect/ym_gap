"""Audit of the record: proved work that does not reach a door (2026-11-23).

Tom, 2026-11-23: "I feel like there are large parts of this proof that you are just ignoring that have been done and
maybe not wired up properly". Reads the last Lean reading of scripts/graph.py (.lake/ymgap_graph/theorems.jsonl,
statements.jsonl) and asks four questions.

  Q1  needed inputs proved elsewhere: theorems on no route whose conclusion is a statement a route needs
  Q2  lifts: theorems on no route whose conclusion is, word for word, the body of a needed predicate at one family
      (the pieces were proved family by family and never assembled at the group)
  Q3  closed statements that are proved, or follow from the sorry, and reach no door
  Q4  dead ends: closed statements concluded by theorems of YMGap/ that no theorem uses and no door reaches

"on a route" is graph.py's: a theorem a door's proof uses. A door concludes YangMills.JointExistenceWithGap.
"""
import collections, json, re, sys, pathlib
ROOT = pathlib.Path(__file__).resolve().parent.parent
W = ROOT / ".lake" / "ymgap_graph"
T = [json.loads(l) for l in open(W / "theorems.jsonl")]
S = {s["name"]: s for s in map(json.loads, open(W / "statements.jsonl"))}
TERMINAL = "YangMills.JointExistenceWithGap"
closed = {n for n, s in S.items() if s["arity"] == 0}
byname = {t["name"]: t for t in T}


SIGN = re.compile(r"^\(\w+ : (0 < \w+|0 ≤ \w+|\w+ ≠ 0|1 ≤ \w+|\w+ ≤ \w+|\w+ < \w+)\)$")
def raw_hyps(t):
    out = []
    for h in t["hyps"]:
        if h.startswith("{") or h.startswith("["): continue
        body = h.split(" : ", 1)[1] if " : " in h else h
        if any(n in h for n in S): continue
        if SIGN.match(h.strip()): continue
        if re.search(r"[→∀∃≤<=∧∨]", body):
            out.append(h)
    return out

# on a route (graph.py)
doors = [t["name"] for t in T if t["concl_head"] == TERMINAL]
on, st = set(), list(doors)
while st:
    x = st.pop()
    if x not in on:
        on.add(x); st += byname[x]["deps"] if x in byname else []
users = collections.Counter(d for t in T for d in t["deps"])

def hyps(t): return set(t["hyp_heads"]) | set(t["hyp_stmts"])
def concls(t):
    if t["iff"]:
        return {x for x in (t["iff_left"], t["iff_right"]) if x} | set(t["concl_stmts"])
    return {t["concl_head"]} if t["concl_head"] in S else set(t["concl_stmts"])

# statements a route needs: hypotheses of on-route theorems, and what those statements unfold to
needed = set()
for n in on:
    needed |= hyps(byname[n]) & set(S)
# statement-level edges from all theorems: hyp -> concl (closed and predicates)
edges = collections.defaultdict(set)
for t in T:
    for d in concls(t):
        for s in hyps(t) & set(S):
            edges[s].add((d, t["name"]))
        if t["iff"]:
            l, r = t["iff_left"], t["iff_right"]
            if l in S and r in S:
                edges[r].add((l, t["name"])); edges[l].add((r, t["name"]))
# statements that reach the terminal through theorems (any arity, joint hypotheses not resolved)
reach = {TERMINAL}
changed = True
while changed:
    changed = False
    for s, ds in edges.items():
        if s not in reach and any(d in reach for d, _ in ds):
            reach.add(s); changed = True

def norm(x):
    x = re.sub(r"\s+", " ", x).strip()
    x = re.sub(r"\(x : ℕ × ℕ\) ", "x ", x)
    x = x.replace("∀ᶠ (x : ℕ × ℕ) in", "∀ᶠ x in")
    return x

FAM = re.compile(r"^(?:fun (\w+) =>|∀ \((\w+) : YangMills\.GaugeGroup\),\s*\w+\.IsSimple →(?:\s*YangMills\.ConnectedStart\.ConnectedGroup \w+ →)?)"
                 r"\s*∀ \(C : YM\.Family \w+\.core\),\s*C\.Makes →(?:\s*C\.path\.levels\.clock\.kernel\.penalty = 1 →)?"
                 r"\s*∀ \(o : YM\.Extraction\.Order\) \(S : YM\.Table C\.book\) \(\w+ : YM\.Spec\.Final C o S\),\s*(.*)$", re.S)
inner = {}
for n, s_ in S.items():
    m = FAM.match(s_["value"])
    if m:
        inner[n] = norm(m.group(3))
# lift edges: a predicate at every simple (connected) group gives the closed statement; a family body at every family
# gives the predicate; a theorem proving a family body gives it from its hypotheses at that family
GRP = re.compile(r"^∀ \((\w+) : YangMills\.GaugeGroup\),\s*\1\.IsSimple →(?:\s*YangMills\.ConnectedStart\.ConnectedGroup \1 →)?\s*([\w.]+) \1$")
lift = collections.defaultdict(set)
for n, s_ in S.items():
    m = GRP.match(s_["value"].strip())
    if m and m.group(2) in S:
        lift[m.group(2)].add((n, "(every group)"))
HEAD = re.compile(r"^([\w.]+) C o$")
inner_head = {n: m.group(1) for n, b in inner.items() if (m := HEAD.match(b)) and m.group(1) in S}
for n, F in inner_head.items():
    lift[F].add((n, "(every family)"))
body_end = collections.defaultdict(set)
for t in T:
    c = norm(t["concl"])
    for n, b in inner.items():
        if b == c:
            for h in hyps(t) & set(S):
                body_end[h].add((n, t["name"] + ("  [RAW: " + "; ".join(x[:80] for x in raw_hyps(t)) + "]" if raw_hyps(t) else "")))
# what reaches the terminal, with the lifts
reachL = {TERMINAL}
changed = True
while changed:
    changed = False
    for src in set(edges) | set(lift) | set(body_end):
        if src in reachL: continue
        if any(d in reachL for d, _ in edges.get(src, ())) or any(d in reachL for d, _ in lift.get(src, ())) \
                or any(d in reachL for d, _ in body_end.get(src, ())):
            reachL.add(src); changed = True
needed |= reachL & set(S)

out = []
P = out.append
P(f"theorems {len(T)}, on a route {len(on)}, doors {len(doors)}, statements {len(S)} ({len(closed)} closed)")
P(f"statements that reach the terminal through theorems: {len(reach & set(S))}")

P("\n## Q1  needed inputs with a proof on no route")
q1 = collections.defaultdict(list)
for t in T:
    if t["name"] in on or t["iff"] or t["name"].split(".")[-1].startswith("not_"): continue
    for d in concls(t) & needed:
        q1[d].append(t)
status = {}
for n in S:
    ps = [t for t in T if t["concl_head"] == n and not hyps(t) & set(S) and not t["hyps"]]
    status[n] = "proved" if any(not p["reaches_sorry"] for p in ps) else ("sorry" if ps else "open")
P("(only theorems whose statement hypotheses are all proved; the rest are other routes from open inputs)")
for d in sorted(q1):
    ts = [t for t in q1[d] if all(status.get(h) == "proved" for h in hyps(t) & set(S))]
    if not ts: continue
    P(f"\n{d}  ({'closed' if d in closed else 'predicate'}; reaches terminal: {d in reach})")
    for t in ts:
        h = sorted(hyps(t) & set(S))
        r = raw_hyps(t)
        P(f"  {t['name']}  [{t['module']}]  from: {', '.join(h) if h else '(no statement)'}"
          f"{'  SORRY' if t['reaches_sorry'] else ''}{'  RAW ' + str(len(r)) if r else ''}")
        for u in r[:2]:
            P("      raw: " + u[:150].replace(chr(10), " "))

def scope(n):
    v = S[n]["value"]
    return ("group" if v.startswith("fun ") else "all", "ConnectedGroup" in v.split("YM.Family")[0],
            "penalty = 1" in v)
def covers(X, Y):
    # every family Y asks about is one X speaks of
    gx, cx, px = scope(X); gy, cy, py = scope(Y)
    if gx == "group" and gy != "group": return False
    if gx == "all" and gy == "all" and cx and not cy: return False
    if px and not py: return False
    return True
lifts_of = collections.defaultdict(set)      # group predicate -> closed statements "at every simple (connected) group"
for Yp, ds in lift.items():
    for d, how in ds:
        if how == "(every group)":
            lifts_of[Yp].add(d)
P("\n## Q2  liftable joins: the family body of X reaches the family body of Y, and no theorem joins X to Y")
# nodes: statements and "body:P" (the family body of a predicate or of a closed all-family statement)
bodies = collections.defaultdict(list)
for n, b in inner.items():
    bodies[b].append(n)
def hyp_text(h):
    h = h.strip()
    if h.startswith("(") and h.endswith(")") and " : " in h:
        return norm(h[1:-1].split(" : ", 1)[1])
    return None
nedges = collections.defaultdict(set)        # node -> {(node, theorem, unmatched raw hypotheses)}
for t in T:
    srcs = set(hyps(t) & set(S))
    unmatched = []
    for h in raw_hyps(t):
        ht = hyp_text(h)
        if ht in bodies:
            srcs |= {"body:" + n for n in bodies[ht]}
        else:
            unmatched.append(h)
    dsts = set(concls(t)) | {"body:" + n for n in bodies.get(norm(t["concl"]), [])}
    for a_ in srcs:
        for d in dsts:
            nedges[a_].add((d, t["name"], tuple(unmatched)))
    if t["iff"]:
        sides = [x for x in (t["iff_left"], t["iff_right"]) if x in S]
        if len(sides) == 2:
            l, r = sides
            nedges[l].add((r, t["name"], tuple(unmatched))); nedges[r].add((l, t["name"], tuple(unmatched)))
for n, F in inner_head.items():
    nedges[F].add(("body:" + n, "(definition)", ()))
    nedges["body:" + n].add((F, "(definition)", ()))
def fam_reach(X):
    start = "body:" + X
    seen = {start: (None, None, ())}
    st = [start]
    while st:
        x = st.pop()
        for (d, th, un) in nedges.get(x, ()):
            if d in seen: continue
            if d in inner and not d.startswith("body:"): continue     # a group-level statement: stay below it
            seen[d] = (x, th, un); st.append(d)
    return seen
def grp_reach(X):
    seen, st = {X}, [X]
    while st:
        x = st.pop()
        for (d, th) in list(edges.get(x, ())) + list(lift.get(x, ())):
            if d not in seen:
                seen.add(d); st.append(d)
    return seen
def path_to(seen, node):
    out = []
    while seen[node][0] is not None:
        x, th, un = seen[node]
        out.append((th, un)); node = x
    return list(reversed(out))
seenpairs = set()
for X in sorted(inner):
    fr = fam_reach(X)
    g = grp_reach(X)
    for node in sorted(fr):
        if not node.startswith("body:"): continue
        Y = node[5:]
        if Y == X or Y in g: continue
        # already joined between their forms at every (connected) group
        if any(Yl in grp_reach(Xl) for Xl in lifts_of.get(X, ()) for Yl in lifts_of.get(Y, ())): continue
        targets = [Y] if scope(X)[0] == scope(Y)[0] else sorted(lifts_of.get(Y, ()))
        for Yt in targets:
            if Yt in g or (X, Yt) in seenpairs or not covers(X, Y): continue
            if scope(X)[0] == "all" and scope(Yt)[0] == "all" and scope(X)[1] and not scope(Yt)[1]: continue
            seenpairs.add((X, Yt))
            pth = path_to(fr, node)
            raw = [u for _, un in pth for u in un]
            P(f"  {X} ⟶ {Yt}  [needed: {Yt in needed}]{'  RAW' if raw else ''}")
            P("      " + " → ".join(th.split(".")[-1] for th, _ in pth))
            for u in raw[:2]:
                P("      raw: " + u[:160].replace(chr(10), " "))
P("\n## Q3  closed statements proved (or from the sorry) that reach no door")
proofs = collections.defaultdict(list)
for t in T:
    if t["concl_head"] in closed and not hyps(t) & set(S) and not t["hyps"]:
        proofs[t["concl_head"]].append(t)
for n in sorted(proofs):
    if n not in reachL and not any(p["name"] in on for p in proofs[n]):
        ps = proofs[n]
        tag = "proved" if any(not p["reaches_sorry"] for p in ps) else "from the sorry"
        P(f"  {n}  [{S[n]['module']}]  {tag}: {', '.join(p['name'] for p in ps)}")

P("\n## Q4  dead ends: closed statements concluded on no route, used by nothing, reaching no door")
q4 = collections.defaultdict(list)
for t in T:
    if t["name"] in on or users[t["name"]]: continue
    d = t["concl_head"]
    if d in closed and d not in reach:
        q4[d].append(t)
for d in sorted(q4, key=lambda d: -len(q4[d])):
    P(f"  {d}  [{S[d]['module']}]  {len(q4[d])}: " + ", ".join(t["name"].split(".")[-1] for t in q4[d][:6]))
P("\n## Q5  open inputs whose body is proved without the name")
openin = [n for n in needed if status.get(n) == "open"]
for n in sorted(openin):
    v = norm(S[n]["value"])
    for t in T:
        if norm(t["concl"]) == v and t["concl_head"] != n:
            P(f"  {n}: {t['name']} [{t['module']}]  from: {', '.join(sorted(hyps(t) & set(S))) or '(no statement)'}"
              f"{'  RAW: ' + '; '.join(x[:80] for x in raw_hyps(t)) if raw_hyps(t) else ''}")
print("\n".join(out))
