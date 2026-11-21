# Assemble YMGap/IcosianOperators.lean from the draft (definitions, units, P12, reps), the new data
# (generators, words, chunk sums) and the proofs checked against Mathlib in scratch_icosian_operators/Bridge.lean.
# Run from ym_gap/:  python3 scratch_icosian_operators/build/assemble.py
import json, re
D = 'scratch_icosian_operators/'
draft = open(D + 'IcosianOperators.lean').read().split('\n')
def L(a, b): return '\n'.join(draft[a - 1:b])
stub = open(D + 'Bridge.lean').read().split('\n')
def S(a, b): return '\n'.join(stub[a - 1:b])
def find(lines, pat, start=0):
    for i in range(start, len(lines)):
        if lines[i].startswith(pat): return i + 1
    raise KeyError(pat)
words = json.load(open(D + 'words.json'))
chunks = json.load(open(D + 'chunks.json'))
cdata = json.load(open(D + 'compute.json'))
U = [tuple(u) for u in cdata['units']]
g0, g1 = [U[i] for i in words['gens']]
def ico(x): return '⟨%s⟩' % ', '.join(str(c) for c in x)
def lit(M): return '[\n' + ',\n'.join('  [' + ', '.join('⟨%d, %d, %d, %d⟩' % tuple(z) for z in col) + ']' for col in M) + ']'

doc = open(D + 'build/docstring.md').read()
defs = L(find(draft, 'set_option autoImplicit'), find(draft, '/-! ## The 120 units') - 1)
defs = defs.replace('open YangMills.E8Block\nopen scoped goldenRatio',
                    'open YangMills.E8Block\nopen YangMills.H4Fold (halfIco)\nopen Polynomial\nopen scoped goldenRatio')
units_blk = L(find(draft, '-- BEGIN GENERATED units'), find(draft, '-- END GENERATED units'))
p12_blk = L(find(draft, '-- BEGIN GENERATED P12'), find(draft, '-- END GENERATED P12'))
reps_blk = L(find(draft, '-- BEGIN GENERATED basis'), find(draft, '-- END GENERATED repsEleven'))
combo_blk = L(find(draft, '/-- The sum of two points of'), find(draft, '/-- **The representatives are in the icosian ring**') - 1)
tvals = L(find(draft, '/-- The eigenvalues, `a + bφ`.'), find(draft, 'def tEleven'))
hecke = L(find(draft, '/-- **At `π = 2`**'), find(draft, '/-! ## Ramanujan at spin 6') - 1)
raman = L(find(draft, '/-! ## Ramanujan at spin 6'), find(draft, 'end YangMills.IcosianOperators') - 1)
for tag in ('two', 'sqrt5', 'eleven'):
    raman = raman.replace('<;> rw [ramGap_%s]' % tag, '<;>\n    simp only [Nat.cast_ofNat, ramGap_%s]' % tag)

# --- the stub, cut into its sections
b0 = find(stub, '/-! ## The bridge'); b1 = find(stub, '/-! ## The algebra of `Ico`')
g_ = find(stub, '/-! ## The group, from two generators'); c_ = find(stub, '/-! ## Cosets')
k_ = find(stub, '/-! ## Sums in chunks'); e_ = find(stub, 'end BridgeTest')
bridge = S(b0, b1 - 1)
# drop rep_gsmul_two (rep_gsmul below is the general form)
i = bridge.index('/-- **Homogeneity**: twice'); j = bridge.index('/-! ### The list operations, over')
bridge = bridge[:i] + bridge[j:]
alg = S(b1, g_ - 1)
alg = alg.replace('namespace Ico\n', '').replace('end Ico\n', '')
names = ['mul_assoc\'', 'gsmul_mul', 'mul_gsmul', 'gsmul_gsmul', 'gsmul_inj\'', 'gsmul_inj', 'halfIco_gsmul_two', 'one2_mul',
         'm1_mul', 'mul_mul_conj', 'gsmul_conjNorm', 'A_gsmul_two', 'B_gsmul_two']
newname = {n: 'ico_' + n.replace("'", '').replace('gsmul_inj', 'gsmul_inj') for n in names}
newname['gsmul_inj\''] = 'ico_gsmul_inj_norm'; newname['mul_assoc\''] = 'ico_mul_assoc'
for n in names:
    alg = re.sub(r'(theorem )' + re.escape(n) + r'(\s)', r'\g<1>' + newname[n] + r'\2', alg)
# inside the old namespace, bare names refer to Ico's
for bare in ['mul', 'gsmul', 'conj', 'A', 'B']:
    alg = re.sub(r'(?<![\w.])' + bare + r'(?![\w\'₀-₉])', 'Ico.' + bare, alg)
alg = alg.replace('Ico.gsmul_conjNorm', 'ico_gsmul_conjNorm').replace('rw [← gsmul_conjNorm, ← gsmul_conjNorm, h]',
                  'rw [← ico_gsmul_conjNorm, ← ico_gsmul_conjNorm, h]').replace('  gsmul_inj h0', '  ico_gsmul_inj h0')
rest = S(g_, e_ - 1)
for n in sorted(names, key=len, reverse=True):
    rest = rest.replace('Ico.' + n, newname[n])
# the stub's mtrace is the draft's
i = rest.index('def mtrace'); j = rest.index('theorem toC_foldr_add')
rest = rest[:i] + rest[j:]

gen_blk = '''/-- The two generators: `units[0]` and `units[24]`. -/
def gen : Bool → Ico
  | false => %s
  | true => %s

theorem gen_mem : gen false ∈ units ∧ gen true ∈ units := by decide +kernel

/-- `−2·1`, the doubled `−1`. -/
theorem units_m1 : (⟨-2, 0, 0, 0, 0, 0, 0, 0⟩ : Ico) ∈ units := by decide +kernel

/-- **Each generator sends the units into twice the units**: `g v = 2 w`, `w` a unit. -/
theorem gen_step_false : ∀ v ∈ units,
    Ico.mul (gen false) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen false) v)) ∧
      halfIco (Ico.mul (gen false) v) ∈ units := by decide +kernel

theorem gen_step_true : ∀ v ∈ units,
    Ico.mul (gen true) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen true) v)) ∧
      halfIco (Ico.mul (gen true) v) ∈ units := by decide +kernel

theorem gen_step : ∀ b, ∀ v ∈ units,
    Ico.mul (gen b) v = Ico.gsmul 2 0 (halfIco (Ico.mul (gen b) v)) ∧ halfIco (Ico.mul (gen b) v) ∈ units
  | false => gen_step_false
  | true => gen_step_true

/-- The words, letter `false` for `gen false`, found by a search from `2·1`: the unit `units[i]` is `words[i]`. -/
def words : List (List Bool) := [
%s]
''' % (ico(g0), ico(g1), ',\n'.join('  [' + ', '.join('true' if c else 'false' for c in w) + ']' for w in words['words']))

after_alg = '''
/-- **Every unit is a word in the two generators.** -/
theorem words_eval : units = words.map (evalWord gen) := by decide +kernel

/-- **The 120 unit icosians are closed under the product** (halved): the product of two of them is twice a third. -/
theorem units_mul : ∀ u ∈ units, ∀ v ∈ units, ∃ w ∈ units, Ico.mul u v = Ico.gsmul 2 0 w :=
  closure_of_words units gen words units_one gen_step words_eval

/-- `−u` is a unit with `u`. -/
theorem units_neg : ∀ u ∈ units, Ico.gsmul (-1) 0 u ∈ units := neg_mem_of units units_mul units_m1
'''

# chunk theorems
ch = ['/-! ## Spin 1 to 6: the sums over the units, in chunks -/', '',
      'theorem chunk_two : opSum 2 units = mzero 2 := by decide +kernel', '',
      'theorem chunk_four : opSum 4 units = mzero 4 := by decide +kernel', '',
      'theorem chunk_six : opSum 6 units = mzero 6 := by decide +kernel', '',
      'theorem chunk_eight_0 : opSum 8 (units.take 60) = mzero 8 := by decide +kernel', '',
      'theorem chunk_eight_1 : opSum 8 ((units.drop 60).take 60) = mzero 8 := by decide +kernel', '']
for n, tag in ((10, 'ten'), (12, 'twelve')):
    m = chunks[str(n)]['size']
    for k, M in enumerate(chunks[str(n)]['chunks']):
        ch.append('def c%d_%d : List (List Zφi) := %s' % (n, k, lit(M)))
        ch.append('')
        lst = 'units.take %d' % m if k == 0 else '(units.drop %d).take %d' % (k * m, m)
        ch.append('theorem chunk_%s_%d : opSum %d (%s) = c%d_%d := by decide +kernel' % (tag, k, n, lst, n, k))
        ch.append('')
    cl = ', '.join('c%d_%d' % (n, k) for k in range(len(chunks[str(n)]['chunks'])))
    tgt = 'mzero 10' if n == 10 else 'P12'
    ch.append('theorem chunks_%s : [%s].foldr madd (mzero %d) = %s := by decide +kernel' % (tag, cl, n, tgt))
    ch.append('')
    ch.append('theorem chunks_%s_length : ∀ A ∈ [%s], A.length = %d := by decide +kernel' % (tag, cl, n + 1))
    ch.append('')
chunks_blk = '\n'.join(ch)

proj = '''theorem P12_length : P12.length = 13 := by decide +kernel

/-- `P12² = 2¹²·120·P12`. -/
theorem units_projection : mmul 12 P12 P12 = mscale (Zφi.ofInt (2 ^ 12 * 120)) P12 := by decide +kernel

/-- Its trace is `2¹²·120`. -/
theorem units_rank_one : mtrace 12 P12 = Zφi.ofInt (2 ^ 12 * 120) := by decide +kernel
'''

reps_thms = '''theorem reps_norm :
    (∀ a ∈ repsTwo, Ico.A a = 8 ∧ Ico.B a = 0) ∧ (∀ a ∈ repsSqrt5, Ico.A a = 8 ∧ Ico.B a = 4) ∧
      (∀ a ∈ repsEleven, Ico.A a = 12 ∧ Ico.B a = 4) := by decide +kernel

theorem reps_count : repsTwo.length = 5 ∧ repsSqrt5.length = 6 ∧ repsEleven.length = 12 := by decide +kernel

theorem reps_nodup : repsTwo.Nodup ∧ repsSqrt5.Nodup ∧ repsEleven.Nodup := by decide +kernel

/-- **The representatives are in the icosian ring**: integer combinations of eight units. -/
theorem reps_in_ring :
    (∀ p ∈ repsTwo.zip certTwo, combo p.2 = p.1) ∧ (∀ p ∈ repsSqrt5.zip certSqrt5, combo p.2 = p.1) ∧
      (∀ p ∈ repsEleven.zip certEleven, combo p.2 = p.1) := by decide +kernel

/-- Every product of a unit and a representative is even, so halving it is exact. -/
theorem even_two : ∀ u ∈ units, ∀ a ∈ repsTwo, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

theorem even_sqrt5 : ∀ u ∈ units, ∀ a ∈ repsSqrt5, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

theorem even_eleven : ∀ u ∈ units, ∀ a ∈ repsEleven, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)) := by
  decide +kernel

/-- **The representatives lie in different cosets**: a unit times one of them, halved, is no other. -/
theorem inequiv_two : ∀ a ∈ repsTwo, ∀ w ∈ units, ∀ a' ∈ repsTwo, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel

theorem inequiv_sqrt5 : ∀ a ∈ repsSqrt5, ∀ w ∈ units, ∀ a' ∈ repsSqrt5, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel

theorem inequiv_eleven :
    ∀ a ∈ repsEleven, ∀ w ∈ units, ∀ a' ∈ repsEleven, halfIco (Ico.mul w a) = a' → a' = a := by
  decide +kernel
'''

hs = '''/-! ## The half-steps of three prime norms -/

/-- The doubled icosians of reduced norm `2`: the units times the five representatives, halved. -/
def halfStepsTwo : List Ico := cosetList units repsTwo

/-- Of reduced norm `φ√5 = 2 + φ`. -/
def halfStepsSqrt5 : List Ico := cosetList units repsSqrt5

/-- Of reduced norm `3 + φ`. -/
def halfStepsEleven : List Ico := cosetList units repsEleven

theorem units_length : units.length = 120 := units_nodup.1

theorem cosetList_length (reps : List Ico) : (cosetList units reps).length = 120 * reps.length := by
  rw [cosetList, List.length_flatMap, units_length.symm]
  simp [List.sum_map_const?]

/-- **`120 (N π + 1)` of them**: 600, 720, 1440. -/
theorem halfSteps_count :
    halfStepsTwo.length = 600 ∧ halfStepsSqrt5.length = 720 ∧ halfStepsEleven.length = 1440 := by
  decide +kernel

theorem mem_cosetList {reps : List Ico} {x : Ico} :
    x ∈ cosetList units reps ↔ ∃ u ∈ units, ∃ a ∈ reps, x = halfIco (Ico.mul u a) := by
  simp only [cosetList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, a, ha, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩
  · rintro ⟨u, hu, a, ha, rfl⟩; exact ⟨u, hu, a, ha, rfl⟩

theorem cosets_norm {reps : List Ico} {N₁ N₂ : ℤ}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (hr : ∀ a ∈ reps, Ico.A a = N₁ ∧ Ico.B a = N₂) : ∀ x ∈ cosetList units reps, Ico.A x = N₁ ∧ Ico.B x = N₂ := by
  intro x hx
  obtain ⟨u, hu, a, ha, rfl⟩ := mem_cosetList.1 hx
  rw [(coset_norm (units_norm u hu) (heven u hu a ha)).1, (coset_norm (units_norm u hu) (heven u hu a ha)).2]
  exact hr a ha

/-- **Reduced norm `π`**, doubled: `A + Bφ = 4π`. -/
theorem halfSteps_norm :
    (∀ x ∈ halfStepsTwo, Ico.A x = 8 ∧ Ico.B x = 0) ∧ (∀ x ∈ halfStepsSqrt5, Ico.A x = 8 ∧ Ico.B x = 4) ∧
      (∀ x ∈ halfStepsEleven, Ico.A x = 12 ∧ Ico.B x = 4) :=
  ⟨cosets_norm even_two reps_norm.1, cosets_norm even_sqrt5 reps_norm.2.1, cosets_norm even_eleven reps_norm.2.2⟩

theorem cosets_nodup {reps : List Ico} (hRn : reps.Nodup)
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (hnormR : ∀ a ∈ reps, Ico.A a ^ 2 + Ico.A a * Ico.B a - Ico.B a ^ 2 ≠ 0)
    (hineq : ∀ a ∈ reps, ∀ w ∈ units, ∀ a' ∈ reps, halfIco (Ico.mul w a) = a' → a' = a) :
    (cosetList units reps).Nodup :=
  cosetList_nodup units reps units_nodup.2 hRn fun hu hu' ha ha' h =>
    coset_inj units reps units_mul units_conj units_norm heven hnormR hineq hu hu' ha ha' h

/-- **No repetitions**: the cosets are disjoint and each has 120 elements. -/
theorem halfSteps_nodup : halfStepsTwo.Nodup ∧ halfStepsSqrt5.Nodup ∧ halfStepsEleven.Nodup := by
  refine ⟨cosets_nodup reps_nodup.1 even_two (fun a ha => ?_) inequiv_two,
    cosets_nodup reps_nodup.2.1 even_sqrt5 (fun a ha => ?_) inequiv_sqrt5,
    cosets_nodup reps_nodup.2.2 even_eleven (fun a ha => ?_) inequiv_eleven⟩
  · rw [(reps_norm.1 a ha).1, (reps_norm.1 a ha).2]; norm_num
  · rw [(reps_norm.2.1 a ha).1, (reps_norm.2.1 a ha).2]; norm_num
  · rw [(reps_norm.2.2 a ha).1, (reps_norm.2.2 a ha).2]; norm_num
'''
hs = hs.replace('''theorem cosetList_length (reps : List Ico) : (cosetList units reps).length = 120 * reps.length := by
  rw [cosetList, List.length_flatMap, units_length.symm]
  simp [List.sum_map_const?]

''', '')

results = open(D + 'build/results.lean').read()

out = ['import Mathlib', 'import YMGap.H4Fold', '', doc, '', defs, '', '/-! ## The 120 units -/', '', units_blk, '',
       L(find(draft, 'theorem units_eq'), find(draft, 'theorem units_conj')), '',
       alg.strip(), '', rest.split('/-! ## Cosets -/')[0].split('theorem rep_gsmul')[0].strip(), '',
       gen_blk, after_alg, '/-! ## Cosets -/', '',
       '/-- The units times the representatives, halved. -/\ndef cosetList (U reps : List Ico) : List Ico := U.flatMap fun u => reps.map fun a => halfIco (Ico.mul u a)',
       '', S(find(stub, 'theorem coset_inj') - 2, find(stub, '/-- The half-steps have the norm') - 1).strip(), '',
       S(find(stub, '/-- The half-steps have the norm'), k_ - 1).strip(), '',
       '/-! ## Spin 6: the projection -/', '', p12_blk, '', proj, '',
       '/-! ## The representatives -/', '', reps_blk, '', combo_blk, '', reps_thms, '', hs, '',
       '/-! ## The Hecke operator at spin 6 -/', '', tvals, '', hecke, '', raman, '',
       chunks_blk, '',
       '/-! ## Over `ℂ`: the operators -/', '', bridge.replace('/-! ## The bridge -/', '').strip(), '',
       S(find(stub, 'theorem rep_gsmul (n'), find(stub, '/-! ## Cosets') - 1).strip(), '',
       S(find(stub, 'theorem cosetSum') - 1, find(stub, '/-- **Different units or representatives') - 1).strip(), '',
       S(k_, e_ - 1).replace('def mtrace (n : ℕ) (A : List (List Zφi)) : Zφi :=\n  ((List.range (n + 1)).map fun k => (A.getD k []).getD k Zφi.zero).foldr Zφi.add Zφi.zero\n\n', '').strip(), '',
       results, '', 'end YangMills.IcosianOperators', '']
txt = '\n'.join(out)
for n in sorted(names, key=len, reverse=True):
    txt = txt.replace('Ico.' + n + ' ', newname[n] + ' ').replace('Ico.' + n + ',', newname[n] + ',').replace('Ico.' + n + ']', newname[n] + ']').replace('Ico.' + n + ')', newname[n] + ')')
open('YMGap/IcosianOperators.lean', 'w').write(txt)
print(len(txt.split('\n')), 'lines', len(txt), 'bytes')
