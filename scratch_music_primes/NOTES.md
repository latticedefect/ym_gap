# Notes on "The Music of the Primes" (A. M. Masullo, 940 pp.)

Source: `music.txt` in this folder (pdftotext -layout of `~/Downloads/the-music-of-the-primes.pdf`).
Page numbers below are the printed page numbers (they coincide with the PDF page index; form-feed count checked).
Written chapter by chapter; later sections may correct earlier ones (marked "CORRECTION").

## Running log (appended per chapter)

### Ch. 1 §§1.1–1.5 (pp. 11–33), read in full

- Front matter p. 6: author says the introduction is "unfinished", the text has "several glitches", "only filling in
  some writing remains on several parts". Footnotes 5, 6 on p. 27 read "Finish!" (§1.3.3 Shell structure and §1.3.4
  Paley–Wiener levels are one-line stubs). §§1.2.4–1.2.6, 1.6.1, 1.6.2 are headings with no text.
- Objects: S(G) Schwartz–Bruhat; S_I(G) I-exponentially decaying SB functions on an R_{>0}-modulated group
  (strict LF, nuclear); Hardy–Sobolev space W^{s,2}_I(G) = completion of S_E(G) in the weighted L² norm
  ∫|φ|² max(|g|^{2a},|g|^{2b})(1+|log|g||²)^{s/2} dμ (p. 11). Theta operator Φ_F(f)(g)=Σ_{ξ∈F^×} f(ξg); global theta
  space H_{0,cont}(F^×,S(A_F)) = S(A_F)/ker Φ_F; S-local version with O^×_{F,S} (p. 12).
- §1.2.1 (p. 13) "Fundamental divisor exact sequence" 0 → |·|^{1/2} H_{0,cont}(F^×,S_0(A_F)) → S_E(C_F) → H_F → 0;
  under Mellin, H_F(χ) ≅ Π_{zeros z of L(·,χ)} C^{N(z)} (jets at the zeros). Uses convexity bound and a sequence of
  horizontal segments where 1/L_f grows polynomially (stated as "requires all the Structure Theorems").
- Spectral side (pp. 13–14): convolution A(φ)ψ = ∫ φ(g)ψ(g^{-1}x) on W^{s,2}_I H_F(χ); claimed nuclear; trace
  = Σ_{ρ: ρ−1/2 ∈ interior of strip C_I} N(ρ) M(φ)(χ|·|^{ρ−1/2}) (for s=0), via Jordan blocks on the basis of δ_z^{(m)}.
  Key claimed fact (§1.4.8, p. 31): δ_z^{(m)} extends continuously to W^{s,2}_{[−a,a]}(C_F) only when z ∈ C_{[−a,a]}.
  So the spectral side in W_I sees only zeros with |Re ρ − 1/2| < a (plus edge zeros for s>0).
- Spectral kernel k_spec,I,φ(x,y) = trace-norm limit of finite-rank kernels; geometric kernel
  k_geom = φ(xy^{-1}) − k_spec (p. 15). Since supp φ ⊂ C_F^{>1+ε}, φ(xy^{-1}) vanishes on the diagonal, so
  ∫ k_geom(x,x) = −∫ k_spec(x,x) = −Σ_{ρ,I} N(ρ) M(φ)(…) (diagonal values defined by Lebesgue differentiation).
- §1.2.2–1.2.3 (pp. 15–16): k_geom = k_S + Σ_{p∤S} k_p ("orbital kernels"); each ∫ k_p(x,x) = 0 (via orbital Schauder
  bases on E_{S_p} = H/PV_{S_p}H and Poisson summation, toy model §1.2.8 p. 16–17); the S-local remnant k_S is
  computed by "a version of" Connes' S-local trace formula. "Once the reduction is made, the problem is solved." (p. 16)
  The exponent 1/2 is forced by the S-adelic Fourier transform turning |x|^a|y|^a on the diagonal into |x|^{2a}.
- §1.2.9 (p. 18–19): PV_v f = f(x) − f(π_v^{-1}x); Mellin turns PV_{S_p} into multiplication by Π_{v∈S_p} L_v^{-1};
  trace of A on E_{S_p} = Σ_{ε} N(·) ∫φχ|·|^{ε} = Σ_v log q_v/μ_v(O^×) Σ_k φ(π_v^k) (Poisson); vanishes if
  supp φ ⊂ C_F^{(1,q_v)}, hence for all but finitely many v when supp φ is compact in (1,∞).
- §1.3 (pp. 21–27): lifting the kernel from C_F×C_F to GL_1(A_F)×C_F by an indentation u_0 (fundamental domain);
  skewered diagonal mass formula (1.3.1.12): ∫_{C_F} k̃_geom(x,x) = ∫_D Σ_{ξ∈F^×} K̃_geom(x,ξx). Divisorial
  stratification by ρ_v = indicator of O^×_v at v; restriction to stratum k+1 = multiply Mellin by Π_{v∈S_{p_{k+1}}}
  L_v^{-1}. Chop K_geom by α_{k+1} − α_k; each piece is k_{S_{p_k}}, claimed diagonal mass 0; as k→∞ the remnant is
  supported on GL_1(A_{F,S})×Ô^× and is k_S. (The limit k→∞ and its exchange with the diagonal integral is not
  discussed on these pages.)
- §1.4 (pp. 27–30) Trace Formula (stated, not proved here): for φ ∈ D(C_F) with φ(C_F^1)=0 and I=[−a,a], any a>0,
  Σ_{v real} ½∫' φ|g|^{1/2}/|1−g| + Σ_{v cx} (1/2π)∫' … + Σ_{v finite} log q_v/μ_v(O^×) ∫'_{F_v^×} φ|g|^{1/2}/|1−g|_v
  = M(φ)(|·|^{1/2}) + M(φ)(|·|^{−1/2}) − Σ_{ρ,I} N(ρ) M(φ)(c_ρ|·|^{−1/2}),
  the sum over zeros c_ρ in the interior of Ω(C_F)_I. Character-by-character form §1.4.1 (p. 28): finite-place term
  Σ_v log q_v Σ_{m≥1}(χ(π_v^m) q_v^{−m/2} φ(q_v^m) + …).
  The left side is Weil's explicit-formula geometric side and does not depend on a; the right side keeps only
  zeros within distance a of the critical line.
- §1.4.2–1.4.5 (pp. 28–30) deduction: test functions φ_{h,ε,z} → t^{−z}1_{t>1}; archimedean terms bounded uniformly
  (Montel), prime sum → L_f'/L_f(s+1/2,χ) on C_{>1}; hence L_f'/L_f(s+½) − δ(1/(s+½)+1/(s−½)) is holomorphic on
  C_{>a}; a arbitrary ⇒ no zeros of L(s,χ) in Re s>1/2; functional equation for Re s<1/2.
- §1.4.6 (p. 30): Weil positivity is not used; trace formula proved only for φ(C_F^1)=0 (support away from norm 1),
  extended "by a continuity argument" from supp ⊂ [1+ε,∞) to (0,1−ε] and then to φ(C_F^1)=0. The author says the
  trace formula for general φ can only be proved after GRH.
- §1.4.7 (pp. 30–31): inputs on the 1-line: L_f(1+it,χ) ≠ 0, polynomial growth in strips, a sequence of heights T_k
  with 1/L_f polynomially bounded on Im s = T_k (Titchmarsh-type), 1/L_f polynomial on 1+iR. Used to transport
  S-local bases to global ones (multiply Mellin by 1/L^S and use residue theorem on boxes).
- §1.4.8 (p. 31): "GRH is a topological phenomenon": the geometric side can be computed inside W^{s,2}_{[−a,a]}
  for any a>0; then the spectral side computed in the same space only sees the strip zeros.
- First observation for the referee section: given Weil's explicit formula (all zeros, same geometric side), the
  stated Trace Formula for one a>0 is equivalent to "no zeros with |Re ρ − ½| ≥ a" (for the class of test
  functions). So the whole content sits in the claim that the geometric computation is the same in W_I for every
  a. Need to find where the a-dependence of k_spec,I disappears in the geometric computation (Ch. 10–12).

### Ch. 1 §§1.7–1.8 (pp. 33–56), read in full
- §1.7.1 Thm 1.7.1.1 (p. 35, "a consequence of a Theorem from Chapter 7"): for finite places of distinct residue
  characteristics the local Euler factors share at most one pole; under Schanuel (or unconditionally for finite-order
  χ) at most one point is a pole of L_v for infinitely many v. Used to choose Sobolev degree ≥ 2[F:Q] so that certain
  coefficient functionals are continuous.
- §1.7.2 (p. 35–36): the Hardy–Sobolev norm ||f||_{a,b} (1.7.2.2); "the zeros play no role" in choosing it; the
  result is "a collection of analogs of the Explicit Formulas of Weil" whose geometric side is identical to Weil's
  and whose spectral side only counts zeros whose point-masses are continuous in the norm. For a = 0 "no trace
  formula can be proved" (p. 37); Expectation 1.7.1 (p. 38) on multiplicities ≤ m_χ, said to be not proved.
- §1.8.3.2 (pp. 45–48): k_spec,I,φ is built by lifting basis elements and singular-value estimates using the
  O(log T) zero count; it is in L²(ν⊗ν^∨). Item (6) p. 48: k_geom is a kernel for A_I(φ)∘P_θ, P_θ = orthogonal
  projection in W^{b,2}_I onto the closure of |·|^{1/2}H_{0,cont}(χ,S_0); this operator is "neither trace class, nor
  Hilbert–Schmidt". Its "diagonal mass" is defined by Lebesgue differentiation; (1.8.3.6) "proto-trace formula"
  ∫k̃_geom(x,x) = −∫k̃_spec(x,x) = −Σ_{ρ,I}. Construction of k_spec "will be explained face to face" (p. 47).
- §1.8.3.3 (pp. 48–52): Paley–Wiener levels = the subquotients with a support condition on f̂, needed so that
  multiplication by |·|^a is continuous; "We are going to omit all of this" (p. 51).
- §1.8.5.1 (p. 55): the deduction cites "Putting everything together from §5.1" — no such section in the letter.

### Ch. 12 §12.5, Ch. 13, start of Ch. 14 (pp. 518–524), read
- **Theorem 12.5.1.1 (Trace Formula), p. 519.** F number field, φ ∈ D(C_F), φ(C_F^1)=0. Identity (12.5.1.1–3):
  Weil geometric side (archimedean principal values + Σ_{v finite} log q_v/μ_v(O^×) ∫' φ|g|^{1/2}/|1−g|_v)
  = M(φ)(|·|^{1/2}) + M(φ)(|·|^{−1/2}) − Σ_{c,I} N(c) M(φ)(c|·|^{−1/2}), c over zeros with σ(c) ∈ 1/2 + I, interior.
  The statement does not say what I is (the proof says "For I = [−α, α]"). χ appears in the proof but not in the
  statement.
- Proof (pp. 519–520), three lines: (i) (11.3.1.4) splits ∫k̃(x,x) = ∫k_S + Σ_{p∤S} ∫k_p; (ii) Thm 11.3.2.1: each
  ∫k_p(x,x) = 0; (iii) Thm 12.4.1.1: ∫k_S(x,x) = Weil geometric side − (M(φ)(|·|^{1/2})+M(φ)(|·|^{−1/2}));
  (iv) (12.5.1.4) ∫k(x,x) = −Σ_{c,I} by "design of the global geometric kernel (Definition 10.4.3.7) and Theorem
  10.4.2.8". Hypotheses on S: contains archimedean, ramified, ramified-for-χ places, Pic(O_{F,S})=1, |supp φ| ⊂ (1/T,T)
  with T < N(p_v) for v ∉ S, φ invariant under Π_{v∉S} O_v^×.
- §12.5 intro (p. 519) says the trace computed is that of the "nuclear operator P^geom_{ρ,a} ∘ A(φ)" with a = 1/2,
  ρ a (Λ,ε)-cutoff (Def. 9.3.3.1), Λ → ∞ with εΛ = o(1). Here a is the |·|^a twist, not the strip half-width.
- End of 12.4.1 proof (p. 518–519): the S-local diagonal integral equals μ_{S,1}(J^1)[φ(1) log(λλ') + Weil local
  terms at v ∈ S] + o(1) as λ, λ' → ∞, by "[Co, §VII, Thm 4, p. 31]" (Connes 1999) and Lemmas B.4.4.3, B.4.4.5, B.4.3.2.
  The log(λλ') term is Connes's divergent term; it is killed by φ(1)=0.
- **Chapter 13 (pp. 521–522) is empty of proofs.** §§13.1, 13.2 are headings only. Theorem 13.3.1.1 is a *different*
  trace formula from 12.5.1.1: spectral side over zeros with σ(c) = 1/2 only, counted with N_spec(c) = min(N(c),
  [F:Q]), on the [F:Q]-codimensional subspace A ⊂ D(C_F) cut out by (13.3.1.2); footnote 1 "Correct statement."
  Theorem 13.3.1.2 (Divisor of L(s,χ)) has no statement: footnote 2 "Insert statement.", footnote 3 "State and
  prove the Main Theorems, also explaining how to deduce them by approximation φ → e^{−s|log t|} as Re(s) > 1."
  So the final theorem (GRH for Hecke L-functions) is stated only in the introduction (§1.4.5 p. 30, §1.8.5.1
  p. 55); it has no numbered statement and no proof in the body.
- §14.1 (p. 524) refers to a "Multiplicity Bound obtained in Theorem 13.3.1.2" — that theorem has no statement.

### Ch. 12 §§12.1–12.4 (pp. 497–519), read in full
- Def. 12.1.1.1 (p. 498) smoothening k̃(x) = lim μ(U_k)^{-1}∫_{xU_k} k over a D'-sequence (Hewitt–Ross §44).
- **Thm 12.1.1.2 (p. 499)**: for nuclear T on L²(G,λ), λ = fμ_G with f continuous nowhere zero, the smoothened
  kernel exists a.e. on the diagonal, is λ-integrable and ∫k̃(x,x)dλ = Trace T; also with a multiplier ρ ∈ L^∞;
  stability under S_1/S_2 limits; and for a Schauder basis expansion. Proof: reduce to positive nuclear and follow
  Brislawn [Bris-a, Thm 3.1] with the maximal theorem of App. A. This is a standard result (Brislawn 1988) adapted
  to LCA groups. Proved in the text (modulo App. A).
- **Thm 12.1.1.3 (p. 502)** Localization: (1) a.e. diagonal points regular for k^geom, k^spec; (2) Trace(P^geom_{ρ,a}∘A(φ))
  = ∫ρ k̃^geom(x,x), Trace(P^spec_a∘A(φ)) = ∫k̃^spec(x,x); (3) if φ(1)=0 then k̃^geom(x,x) = −k̃^spec(x,x) (since
  φ(xx^{-1}) = φ(1) = 0), absolutely integrable, and lim_{Λ→∞,εΛ=o(1)} Trace(P^geom_{ρ,a}∘A(φ)) = ∫k̃^geom(x,x).
  So the "geometric side" is, by construction, minus the spectral trace; any information must come from computing
  the same diagonal integral a second way.
- Remark 12.1.1.4 (p. 503): P^geom_a∘A(φ) is not nuclear and not Hilbert–Schmidt (non-compactness of C_F); hence
  the truncations by (Λ,ε)-cutoffs.
- §12.2 (pp. 504–513): indentations (Bourbaki INT VII), Prop. 12.2.2.2 (lift of a kernel from G/H to G with diagonal
  mass ∫_{G/H} ũ(x,x) = ∫_D Σ_{h∈H} Ψ(ũ)(x,h^{-1}x)), proved (Fubini–Tonelli, standard). Prop. 12.2.2.4 (p. 512):
  for an exhaustive filtration G_k by open subgroups with G_{k+1}/G_k ≅ Z, the tail β_k-part of the lifted kernel has
  skewered diagonal mass → 0 (dominated convergence). This is the only "k → ∞" limit statement found so far; it
  needs ũ(x,x) absolutely integrable on G/H (hypothesis), and applies to the kernel cut by indicator of the
  complement G − G_k, i.e. to *ideles with large divisorial part*, not to the convergence of the Paley–Wiener /
  orbital-basis expansions.
- **§12.3 "Putting the pieces together: global to S-local deconstruction of the geometric kernel" (p. 514) is
  empty: its only content is footnote 1 "Include section."** This is the section that should identify the
  global remnant k_S (from the W_I geometric kernel) with the S-local kernel k^PW_{S,φ,λ,λ'} of §12.4.
- **Thm 12.4.1.1 (S-local trace calculation), p. 514**: S finite, containing archimedean and ramified places,
  Pic(O_{F,S}) = 1, φ ∈ D(C_F) invariant under Ô^×_{Σ−S}. Then
  μ_{S,1}(J^1)^{-1}∫_{J_{F,S}} k^PW_{S,φ,λ,λ'}(x,x)dμ_S = Σ_{v∈S} (local Weil principal values) + φ(1)log(λλ') + o(1)
  as λ, λ' → ∞. Proof (pp. 514–519) is Connes's computation ([Co, §VII Thm 4]; [Me1 §3.4]): S-adelic Fourier
  cutoff P̂_{ρ,λ'} composed with A_φ̃ and the multiplicative cutoff P_{ρ,λ}, kernel computed via Pettis integrals,
  diagonal mass via Parseval, change of variables w = xu, then Connes's lemma and Lemmas B.4.4.3, B.4.4.5, B.4.3.2.
  Footnotes in the proof: 2 "Extend Definition 9.3.3.1 so as to allow cutoffs whose support is over (0,λ] … Return
  here and change the choice of smooth cutoff … Then study the convergence of the integral in (12.4.1.23) …";
  3 "See previous footnote."; 4 "Return here after the Proposition is updated." So the cutoff used is not the one
  defined, and the convergence of (12.4.1.23) under the intended cutoff is flagged by the author as still to study.
  Note: the operator traced here (R_ρ A(φ) on E = |·|^{1/2}H_{0,cont}(O^×_{F,S},S_00(A_{F,S}))) is S-local and
  has no strip parameter I in it; the bridge from the global W_I-kernel to it is §12.3 (empty).

### Ch. 11 (pp. 475–496), read: §11.1.2, §11.2.1, §11.2.2 statement, §11.3 in full; §11.1.1 skimmed
- **Thm 11.1.2.1 "Existence of S-local carvings on the 0-line" (p. 480)**, footnote 3 "Return here." Hypothesis
  s ≥ 2[F:Q]. Works in W^{s,2}_0 (a = 0, the Sobolev "0-line"), with a one-sided cutoff ρ = 1_{C^{>1/Λ}} (or
  1_{(1/Λ,Λ)}). Claims: (1) the limit over a cofinal sequence S_k of the closures W_{0,ρ} PV_{S_k}H exists and is
  independent of the sequence (proved: it is an intersection of a decreasing family); (2) strict inclusions; proof
  of (2) has footnotes 4, 5 "Return here." and the strictness for the cut-off spaces is argued by contradiction in
  two lines; (3) the limit space is the closure of ρ(g)Σ_ξ (f ⊗ Π_{v∉S}1_{O_v^×})(ξg) (proved via Prop. 11.1.1.2:
  pointwise convergence plus a domination J_F(α) — dominated convergence on C^{>1/Λ}).
  This is how the Mertens obstruction (p. 39) is met: convergence only on the half C^{>1/Λ} with Λ fixed. The
  limits k → ∞ and then Λ → ∞ are taken in that order; no uniformity in Λ is stated.
- Def. 11.2.1.1 / Thm 11.2.1.2 (pp. 487–488) Absolute Paley–Wiener levels and "condensation": P^PW_{S,Λ0,a} → P^geom_a
  strongly as Λ0 → ∞, and P^geom_{ρ,a}∘A(φ)∘P^PW → P^geom_{ρ,a}∘A(φ) in trace norm (by Cor. C.3.5.5). Invariant
  version Def. 11.2.1.3 / Thm 11.2.1.4. Short proofs via density (Prop. 7.3.2.2).
- Thm 11.2.2.1 "Orbital Nuclearity on the 0-line" (p. 490): on E^s_{0,S_p} = W^{s,2}_0 H / PV_{S_p} W^{s,2}_0 H
  (s ≥ 2[F:Q]) convolution A(φ) is nuclear with trace Σ_{ε_p} N_s(ε_p) ∫φχ|·|^{ε_p}.
- §11.3.1 (pp. 492–495) repeats the introduction's divisorial stratification verbatim, including the sentence "here
  I am omitting several items … We are going to omit all of this from this overview" inside the body text.
  (11.3.1.4): k_{p_k}(x,y) := (α_{k+1} − α_k) k_geom,I,φ(x,y).
- **Thm 11.3.2.1 "Orbital traces on the Paley–Wiener levels" (p. 495)**: hypotheses S ⊃ archimedean, ramified over
  Q, ramified for χ; φ invariant under Π_{v∉S}O_v^×; Pic(O_{F,S}) = 1; a = 1/2; s > 1; I = [−α,α], α ≥ 0; supp φ ⊂
  C_F^{>1}. Claim (11.3.2.1): the skewered diagonal mass Σ_ξ ∫_{E^1}∫ ((α_{k+1}−α_k)k^∆_geom,a,I,s,φ)(τ(t),ξgτ(t))
  = (log q_v/μ_v(O^×)) Σ_k φ(π_v^k) (zero when supp φ ⊂ (1,q_v)). Proof (pp. 495–496, one page): multiply by α_{k1}
  in the second variable, converge by Thm 11.1.2.1 and Prop. 12.2.2.2; "As k1 → +∞ the effect of this latter on the
  arbitrary Schwartz–Bruhat function matches the effect of convolution"; "the same method used in the estimates
  from Theorem 10.3.2.1 shows that such operator is the limit of the finite rank kernels"; then Λ → ∞ and
  Poisson summation (Prop. B.4.1.2).
  Observations: (i) the theorem is for a = 1/2 in W_a, but the bases it uses (Thm 11.1.2.1, 11.2.2.1) are on the
  0-line W_0; the passage between the two is not written. (ii) The step "effect … matches convolution" is where the
  spectral part k_spec,I of k_geom is dropped from the truncated piece; the truncation (α_{k+1}−α_k) in one variable
  is not shown to preserve the property that k_spec annihilates the theta subspace. (iii) The right side does not
  depend on I, yet Σ_k (pieces) + k_S = ∫k̃_geom = −Σ_{ρ,I}, which does depend on I unless there are no zeros off
  the line: so this theorem, together with Thm 12.4.1.1 and the empty §12.3, is exactly where GRH is being
  asserted. Each of these three is proved by reference to "the same method" or not written.

### Ch. 10 key statements (pp. 433–474), read: Thm 10.2.2.1, Prop 10.2.2.2, Cor 10.2.2.3, Thm 10.4.2.8 (statement
### and proof), Def 10.4.3.7, start of §10.4.3; the rest only listed
- Thm 10.2.2.1 (p. 445) Spectral Markushevich basis on the I-based strip: η_{χ,t,b,m}(g) = χ(g)|g|^{it+b}(log|g|)^m
  for zeros of L at the strip points, m < N_{I,s} (full multiplicity inside, capped by ⌊(s−1)/2⌋+1 on the edges
  b = ±α), form a Markushevich basis of the quotient H^s_{F,a,I}. Proof: one sentence ("same method as …
  Theorem 10.2.1.1, with Theorem 9.3.2.6 replacing Lemma 9.3.2.1") plus footnote 6 "Return here." The fact that
  point-masses off the closed strip are not continuous on W_I is elementary (weighted L² / Hardy space of a strip)
  and believable; it is the reason the spectral side sees only strip zeros.
- **Thm 10.4.2.8 (Spectral side: convolution after projection), p. 463**: Trace(M_ρ∘A(φ)∘P^spec_a) =
  Trace(A^spec_a(φ)) + o(1) as Λ → ∞. Proof estimates S_1 norms of rank-one pieces by
  Σ N^{2N−1}|M(φ)^{(i)}(b+it)|² and says "The argument for the proof of Theorem 10.3.2.1 can now be repeated";
  **footnote 8 (p. 464): "Return here and complete proof."** This theorem is one of the two inputs cited for
  (12.5.1.4) in the proof of the main Trace Formula.
- Def 10.4.3.7 (p. 473): k^spec_{φ,a,I,s}(x,y) := k(x,y) w_{I,s}(y)^{-1} with w_{I,s} = max{|g|^{2a},|g|^{2b}}(1+|log|g||²)^{s/2}
  (the "b" here is undefined in the definition; elsewhere the weight is max{|g|^{2α},|g|^{−2α}}); k is the kernel of
  Thm 10.4.3.5; k^geom := φ(xy^{-1}) − k^spec.
- §10.4.3 p. 465: the dual of the divisor quotient is generated by D_{ρ,m}ϕ = ∫ϕχ|g|^ρ(log|g|)^m, by Thm 7.1.4.2.

### Count of the author's unfinished-work footnotes
43 footnotes of the form "Return here." / "Finish!" / "Include section." / "Insert statement." / "Correct statement." /
"State and prove the Main Theorems …" / "Return here and complete proof." Pages: 9, 27 (×2), 199, 200, 230, 234, 236,
250, 294, 295 (×2), 414–417 (×5), 426, 435–438 (×5), 446, 462, 464, 475 (×2), 480, 482 (×2), 483, 514, 515 (×2),
522 (×3), 528, 683, 717, 862. The load-bearing ones: p. 446 (Thm 10.2.2.1), p. 464 (Thm 10.4.2.8), pp. 480–483
(Thm 11.1.2.1 and §11.2), p. 514 (§12.3 empty), p. 514–515 (Thm 12.4.1.1 cutoff), p. 522 (Ch. 13).

### Other statements checked (read the statement, and the proof where noted)
- Thm 6.3.2.1 Global Converse Theorem (p. 304): Mellin transform Z identifies H_{0,cont}(χ|C^1,S(A_F)) (χ|C^1 ≠ 1) with
  the closed subspace L(s,χ)O(C) ∩ AS(C) of the Schwartz–Bergman space AS(C); for χ|C^1 = 1 the same with the factor
  (s+it_0)(1−s−it_0) and a residue sequence. Statement read, proof not read. This is the "divisor exact sequence".
- Thm 7.1.3.2 On polar multiplicities (p. 324), statement and proof of (1)–(3) read: (1) two local Euler factors at
  distinct residue characteristics share at most one pole (Q-linear independence of log p); (2),(3) bounds by |S|,
  r1+r2, r2, [F:Q] with exceptions; (3)(b) uses Schanuel's conjecture. Elementary; proved.
- Thm 7.1.4.2 Spectral bi-orthogonal sequences (p. 326), statement read: the orthogonal of the ideal Λ(s,χ)O(C) in
  O(C)' is Π_ρ (jets δ_ρ^{(m)}, m < N(ρ)); they admit a bi-orthogonal sequence in H_F(χ).
- Thm 7.4.2.1 Strong topologies and nuclearity II (p. 367), statement and proof read: on E_{S_p} the induced
  convolution is "strongly nuclear" with trace Σ_{ε_p} N(·)∫φχ|·|^{ε_p}. Proof: "The same argument as for Theorem
  7.4.1.1 …" and "upon repeating the calculation from (11.2.2.12) of Theorem 11.2.2.1" (a forward reference).
- Cor 7.5.0.3 Strong co-primality (p. 379): Λ(s,χ)u + Π_{v∈S}(1−χ(p_v)q_v^{−s})v = ϕ for any ϕ ∈ AS(C) (a Bezout
  identity in the Schwartz–Bergman space; uses non-vanishing on the 1-line, p. 368).
- **Thm B.4.4.7 Idelic Explicit Formulas (p. 623)**, statement read: for every φ ∈ D(C_F), Σ over *all* zeros c of
  L of ∫φ c|g|^{−1/2} = M(φ)(|·|^{−1/2}) + M(φ)(|·|^{1/2}) − (archimedean and finite Weil principal values), with
  1/μ_1(C^1) normalisations; footnote 24 "the right side should be double-checked". This is Weil's explicit
  formula (standard; the text gives its own proof in B.4, not read).

## 1. Spine

Final claim (only in the introduction, §1.4.5 p. 30 and §1.8.5.1 p. 55; Ch. 13, where it should be stated and
proved, is empty — p. 522 footnotes "Insert statement", "State and prove the Main Theorems"): for every number field
F and every continuous unitary Hecke character χ of C_F, the completed Hecke L-function L(s,χ) has no zeros with
Re s > 1/2, and by the functional equation none with Re s < 1/2 (GRH for Hecke L-functions; abelian case only; §14.3
"higher rank" not read, its heading is on p. 536). The higher-rank and function-field cases are explicitly excluded
(p. 33, §14.2).

Chain (each link: number, page, content, status):
1. Schwartz–Bruhat spaces S(G), S_I(G), S_E(G) on R_{>0}-modulated LCA groups; strict LF, nuclear, Montel (Ch. 2, App.
   D). Standard material re-proved. [proved in text; not read]
2. Theta operators Φ_F, Φ_{F,S}; spaces H_{0,cont}(F^×,S(A_F)), H_{0,cont}(O^×_{F,S},S(A_{F,S})) and isotypes; decay
   estimates; adelic Riemann–Roch (Thm 2.2.3.2, p. 82). [proved; not read]
3. Idelic zeta functions, Tate's thesis, Weil's identity μ_v(O_v^×)Z_v(1_{O^×}) = L_v^{-1}Z_v(1_O) (Thm 3.4.1.1 p. 143,
   3.4.3.3 p. 152). [standard; proved; not read]
4. Periodic Schauder bases (Ch. 4): exponential system on S(R_{>0}/γ^Z) and twisted versions on monogenic quotients
   (Lemma 4.2.1.2 p. 162, Thms 4.5.2.3, 4.6.1.5, 4.6.2.1). [proved; not read]
5. Structure Theorems I–V (Thm 5.2.1.1 p. 230, 5.4.1.1 p. 265, 5.5.3.2/5.5.3.4 pp. 282–285, 6.1.2.1 p. 288, 6.2.1.1
   p. 295): topology of theta spaces; S-local Čech sequence; strong duals; local-within-global; every χ-isotypic
   global theta function is Φ_F(f_S ⊗ ⊗_{v∉S}1_{O_v}). Weil principal value operators PV_v (§5.3). [proved; not read;
   several "Return here" footnotes on pp. 230–250, 294–295]
6. Global Converse Theorem 6.3.2.1 (p. 304): Mellin image of the theta isotype = L(s,χ)O(C) ∩ AS(C). Hence the divisor
   exact sequence (1.8.3.2): S_E(C_F)/theta ≅ jets at the zeros. [proved; statement read]
7. Ch. 7: polar multiplicities (Thm 7.1.3.2, read), spectral bi-orthogonal sequences (7.1.4.2), orbital Schauder bases
   on E_{S_p} = H/PV_{S_p}H and on Paley–Wiener levels (7.3.1.6, 7.3.3.4), nuclearity and orbital traces on the
   locally convex level (7.4.1.1, 7.4.2.1), strong co-primality (7.5.0.1). Uses non-vanishing of L_f on Re s = 1 and
   Bagchi-type strong recurrence of partial Euler products (App. B.5). [proved in text; only statements read]
8. Ch. 9: Hardy–Sobolev spaces W^s_I(G), Paley–Wiener theorems I–IV (9.2.1.2–9.2.2.13), continuous point
   evaluations exactly on the strip (Cor 9.2.2.5 p. 414), approximate units, nuclearity of smoothly truncated
   regular representation (Thm 9.3.3.5 p. 429). [proved; not read; footnotes "Return here" pp. 414–417, 426]
9. Ch. 10 spectral side: spectral Markushevich basis on the strip (Thm 10.2.2.1 p. 445, proof one line + "Return
   here"); spectral nuclearity I/II (10.3.1.1, 10.3.2.1, not read); Thm 10.4.2.8 (p. 463) Trace(M_ρ A(φ)P^spec) →
   Σ_{zeros in strip} N M(φ) [proof ends "Return here and complete proof"]; kernels k^spec, k^geom = φ(xy^{-1}) − k^spec
   (Def 10.4.3.7 p. 473).
10. Ch. 12 §12.1: Brislawn-type trace = ∫ smoothened diagonal (Thm 12.1.1.2, proved) and localisation Thm 12.1.1.3:
    for φ(1) = 0, ∫k̃^geom(x,x) = −∫k̃^spec(x,x) = −Σ_{ρ,I}. [proved, given 9]
11. §12.2: lifting to GL_1(A_F)×GL_1(A_F) with indentations; skewered diagonal mass (Prop 12.2.2.2); tail vanishing
    (Prop 12.2.2.4). [proved; standard measure theory]
12. Ch. 11: S-local carvings on the 0-line with one-sided cutoff (Thm 11.1.2.1, partly "Return here"); Paley–Wiener
    condensation (Thms 11.2.1.2, 11.2.1.4); orbital nuclearity on the 0-line (Thm 11.2.2.1); **orbital traces
    Thm 11.3.2.1 (p. 495)**: each stratum piece (α_{k+1}−α_k)k^geom has diagonal mass (log q_v/μ_v)Σφ(π_v^k) = 0 for
    p outside S. [proof one page, by "the same method"; see §5]
13. **§12.3 (p. 514) global-to-S-local deconstruction: empty ("Include section.")** [asserted without proof]
14. **Thm 12.4.1.1 (p. 514) S-local trace** = Weil local terms at v ∈ S + φ(1)log(λλ') + o(1), via Connes [Co §VII
    Thm 4] and Meyer [Me1 §3]. [proved, adapting Connes; author's footnotes say the cutoff must be changed and a
    convergence restudied]
15. **Thm 12.5.1.1 Trace Formula (p. 519)**: for φ ∈ D(C_F), φ(C_F^1) = 0: Weil geometric side = M(φ)(|·|^{1/2}) +
    M(φ)(|·|^{−1/2}) − Σ_{zeros c with σ(c) ∈ 1/2 + int I} N(c)M(φ)(c|·|^{−1/2}). Proof = 10 + 12 + 13 + 14 in five
    lines. [proved modulo the gaps in 9, 12, 13, 14]
16. Deduction of GRH (§1.4.2–1.4.5, p. 28–30): approximate φ_z(t) = t^{−z}1_{t>1} by test functions; archimedean
    terms bounded (Montel); prime sum → L_f'/L_f(z+1/2); spectral sum holomorphic off the strip; hence L_f'/L_f(s+½)
    − δ(…) holomorphic on Re s > a; a arbitrary ⇒ GRH. [sketched in the introduction only; Ch. 13 empty]

Shortcut the text does not take: Thm 12.5.1.1 and the text's own Thm B.4.4.7 (Weil explicit formula over all zeros)
have the same geometric side; subtracting gives Σ_{zeros with |σ−1/2| ≥ a} N(c) M(φ)(c|·|^{−1/2}) = 0 for all φ with
φ(C^1) = 0, which already forces GRH. So link 15 for a single a > 0 *is* (equivalent to) zero-freeness outside the
strip of half-width a; the deduction 16 is routine once 15 holds.

## 2. Where the sign comes from

There is no inequality or positivity in the argument; the author says so (§1.4.6 p. 30, §1.7.2 p. 35: Weil's
positivity criterion is not used; positive-type φ = ψ*ψ^∨ with φ(C^1) = 0 is identically zero). The exclusion of
zeros off the line rests on a **topological truncation plus an a-independence claim**:
- Spectral side (link 9): in the Hardy–Sobolev space W_I(C_F), I = [−a,a], the point masses δ_z (Mellin evaluation)
  are continuous only for z in the strip |Re z| < a (edges with capped multiplicity for Sobolev degree s > 0). So the
  quotient of W_I by the closure of the theta functions has a basis indexed only by zeros with |Re ρ − ½| < a, and
  the trace of the induced convolution is Σ_{ρ,I}N(ρ)M(φ)(ρ−½) (p. 13–14, 31, 445). This part is elementary and
  believable.
- Geometric side (links 11–14): the same diagonal mass, ∫k̃^geom(x,x) = −Σ_{ρ,I} (identity (12.5.1.4) p. 520), is
  recomputed by chopping the lifted kernel along the divisorial stratification of the ideles; each stratum piece is
  claimed to have mass exactly (log q_v/μ_v) Σ_k φ(π_v^k) (Thm 11.3.2.1, p. 495), which is 0 for supp φ ⊂ (1,q_v), and
  the remnant is the S-local Connes computation (Thm 12.4.1.1, p. 514), which gives the archimedean and S-local
  Weil terms. None of these values depends on a.
- Mechanism in one line: "an I-dependent quantity (strip-truncated zero sum) is shown equal to an I-independent
  quantity (Weil's prime-and-archimedean side)". With Weil's explicit formula this forces the zeros outside every
  strip to contribute nothing. The author calls this "GRH is a topological phenomenon" (§1.4.8 p. 31). The exact
  identity: (12.5.1.1)–(12.5.1.3), p. 519.
- Where the a-dependence must disappear: in Thm 11.3.2.1 (proof p. 495–496: the truncated piece is said to act on
  basis elements "as convolution", which drops k^spec,I) and in the unwritten §12.3 (identifying the global remnant
  with the S-local kernel of §12.4). That is the load-bearing step.

## 3. Formalisation inventory

Mathlib status is my belief as of my knowledge; "unsure" where I could not be sure. No Lean was consulted.

| # | Item (page) | Standard / new | Depends on | Size | Mathlib |
|---|---|---|---|---|---|
| 1 | Polar multiplicities Thm 7.1.3.2(1) (p. 324): local Euler factors at distinct residue characteristics share ≤ 1 pole | standard-elementary (Q-lin. indep. of log p) | unique factorisation | small | no packaged lemma; ingredients present (Nat.factorization, Real.log) |
| 2 | Toy model §1.2.8 / Lemma 4.2.1.2 (p. 16, 162): exponential system on C^∞(R_{>0}/γ^Z), trace of convolution = Σ M(φ)(2πim/log γ) = log γ Σ_k φ(γ^k) (Poisson) | standard | Fourier series on circle, Poisson summation | small–medium | Fourier series on AddCircle and Poisson summation for Schwartz functions on ℝ exist; Mellin transform exists (Mathlib.Analysis.MellinTransform); the trace statement does not |
| 3 | Brislawn trace theorem Thm 12.1.1.2 (p. 499): trace of nuclear T on L²(G) = ∫ Lebesgue-smoothened kernel on diagonal | standard (Brislawn 1988) | trace-class operators, Lebesgue differentiation | medium–large | Lebesgue differentiation exists for Vitali families / doubling measures (VitaliFamily.ae_tendsto_average); trace-class operators on infinite-dim Hilbert spaces: I believe not in Mathlib (unsure) |
| 4 | Indentation / skewered-diagonal mass Prop 12.2.2.2 (p. 508) and tail vanishing Prop 12.2.2.4 (p. 512) | standard measure theory | quotient Haar measures, fundamental domains, Fubini | medium | fundamental domains (IsFundamentalDomain) and quotient measures exist; this exact statement no |
| 5 | Weil's identity Thm 3.4.1.1 (p. 143): μ(O^×)Z(1_{O^×}) = L_v^{-1}Z(1_O) | standard (Tate) | local Haar measure, local zeta integrals | small–medium | local fields partly; local zeta integrals no |
| 6 | Global Converse Thm 6.3.2.1 (p. 304): Mellin image of theta isotype = L·O(C) ∩ AS(C) | new formulation of Tate/Weil | Tate's thesis, Schwartz–Bergman spaces, convexity bound | large | Tate's thesis not in Mathlib; Hecke characters/L-functions not (Dirichlet L-functions are, with non-vanishing on Re s = 1) |
| 7 | Hardy–Sobolev spaces W^s_I and Paley–Wiener for strips (Thms 9.2.1.2–9.2.2.13, pp. 404–418); point evaluations continuous exactly on the strip (Cor 9.2.2.5) | standard-in-spirit (Hardy spaces of strips), new packaging | Mellin–Plancherel | medium | Mellin inversion yes; Hardy spaces of strips no |
| 8 | Weil explicit formula for Hecke L-functions, idelic form Thm B.4.4.7 (p. 623) | standard (Weil 1952) | Tate's thesis, Hadamard product / residue theorem on boxes, zero counting O(log T) | research-scale formalisation | no (zeta: Riemann zeta and its functional equation, non-vanishing on Re s = 1 exist; no explicit formula; unsure about Hadamard products) |
| 9 | Connes S-local trace Thm 12.4.1.1 (p. 514) | standard (Connes 1999 §VII Thm 4, Meyer) | S-adelic Fourier transform, Weil principal values (Lemmas B.4.4.3, B.4.4.5, B.4.3.2) | large | no |
| 10 | Orbital Schauder bases and orbital traces (Thms 7.3.1.6, 7.3.3.4, 7.4.2.1, 11.2.2.1, 11.3.2.1) | new | 2, 4, 5, 6, LF-space theory, open mapping for LF | research | Schauder bases: unsure (I do not recall a general Schauder basis API); LF-spaces, nuclear Fréchet spaces: no |
| 11 | Spectral Markushevich basis and spectral nuclearity (Thms 10.2.2.1, 10.3.1.1, 10.3.2.1, 10.4.2.8) | new | 6, 7, zero counting | large | no |
| 12 | S-local carvings Thm 11.1.2.1 (p. 480) | new | Prop 11.1.1.2 (dominated convergence of theta sums) | medium | ingredients (dominated convergence) yes |
| 13 | Trace Formula Thm 12.5.1.1 (p. 519) | new | all of the above + empty §12.3 | research (and not complete in the text) | no |
| 14 | Strong co-primality Cor 7.5.0.3 (p. 379) | new | 6, Bagchi recurrence (B.5.3.3), Kronecker–Weyl (B.5.2.1) | medium–large | Kronecker–Weyl: unsure (equidistribution of irrational rotations exists in some form) |
| 15 | Montel's theorem (used §1.4.3) | standard | — | small if present | unsure |
| 16 | Pettis integral (App. C.4), topological tensor products, nuclear operators on lctvs (App. C) | standard | — | large | no |

Items 1, 2, 3, 4, 5 are self-contained and reusable outside this manuscript.

## 4. Things that bear on the lattice gauge project

Shapes against inputs (a)–(d):
- (a) contraction/spectral gap off the top eigenvector for a transfer semigroup: nothing of this kind. The nearest
  objects: the semigroup action of C_F^{≥1} (test functions supported in C_F^{>1}, needed because the closed
  subspaces are stable only under C_F^{≥1}, p. 46); Lemma 9.3.1.5 (p. 461) — the regular action on W_I is not unitary,
  operator norm grows slowly in |log|g||; nuclearity of smoothly truncated convolution (Thm 9.3.3.5 p. 429). No gap,
  no decay rate, no top eigenvector.
- (b) Hecke averaging on a finite set of classes with a Ramanujan bound: none. All 203 "Hecke" hits are "Hecke
  character(s)" / "Hecke L-function(s)" (incl. running heads "ZEROS OF HECKE L-FUNCTIONS"); no Hecke operators,
  correspondences, or algebras. The only one-place averaging operators are the periodisation Φ_γ(ϕ)(x) = Σ_k ϕ(γ^k x)
  (p. 17) and Weil's principal value operator PV_v f = f(x) − f(π_v^{-1}x) (p. 18), whose Mellin multiplier is
  1 − χ(π_v)q_v^{−s} (one local Euler factor). "Ramanujan" (1 hit) is the journal name in the bibliography (p. 936).
  A "model bounding other correlations by its matrix elements": the closest is Prop 10.2.2.2 (p. 446), a uniform
  two-sided norm bound 1/C ≤ ||η_{χ,t,b,m}|| ≤ C on all spectral basis vectors, used to sum rank-one pieces in trace norm.
- (c) SOS/positivity certificate for a quadratic form with one pole term removed: the manuscript avoids positivity.
  Relevant negative fact (p. 35): Weil's positivity uses φ = ψ*ψ^∨, and the only such φ with φ(C^1) = 0 is 0, so their
  test class contains no positive-type functions. The "pole term removed" shape appears as: the pole terms
  M(φ)(|·|^{±1/2}) vanish for φ not C^1-invariant (p. 28); Connes's divergent term φ(1)log(λλ') (Thm 12.4.1.1 p. 514)
  is removed by φ(1) = 0; Weil's identity removes one Euler factor per place. No certificate.
- (d) log-partition doubling: nothing with this shape. Nearest: Prop 12.2.2.4 (p. 512), tail of an exhaustive
  filtration by open subgroups with G_{k+1}/G_k ≅ Z contributes → 0 to a diagonal mass (dominated convergence, no
  rate); the Mertens obstruction (p. 39: infinite Euler products do not converge in the strip) and Euler products on
  the 1-line (App. B.7, Thms B.7.2.1, B.7.2.4).
- Trace formulas with a positive side: none positive. Trace = diagonal mass (Thm 12.1.1.2) is proved by writing a
  nuclear operator as A1 − A2 + i(A3 − A4) with Ai positive (p. 499) — the only positivity.
- Convolution kernels with orbital decompositions: yes, this is the technical core. Lift a kernel on G/H × G/H to
  G×G via an indentation u_0 (Lemma 12.2.1.1 p. 504) and compute its diagonal mass as an orbital sum over skewered
  diagonals (x, h^{-1}x), h ∈ H (Prop 12.2.2.2, (12.2.2.4)–(12.2.2.7) p. 508) — the same shape as a Selberg/
  Arthur orbital expansion, here for GL_1 and H = F^× or O^×_{F,S}. Orbital pieces evaluated by Poisson summation
  (toy model p. 16–17; Thm 11.3.2.1). If our transfer-operator trace needs an orbit-by-orbit expansion of a kernel
  on a quotient, Props 12.2.2.2 and 12.2.2.4 are clean, standard-measure-theory templates.
- Heat kernels: none ("heat kernel" is only the BGV bibliography entry, p. 933). Spectral gaps: none.
- Word report:
  - "design" (65): always "by design of …" = "by construction" (e.g. p. 461 "By design of P_{ρ,a} from Def. 10.4.1.3";
    p. 520 "by design of the global geometric kernel"). Spread pp. 57–924. No combinatorial designs.
  - "pairing" (64): duality pairings ⟨·,·⟩_{s,2}, ⟨·,·⟩_{I,s} between W^s_I and W^{−s}_I (pp. 397–499), Fourier/duality
    in App. C/D (pp. 559–758), and twice "positivity of the intersection pairing" (Deligne analogy, pp. 30, 35).
  - "Hecke" (203): Hecke characters and Hecke L-functions only (see (b)).
  - "lattice" (41): full lattices in R^N and lattice-point counting for theta decay (Prop 2.2.1.3 p. 76, §2.4
    pp. 106–115 "asymptotic behaviour as |g| → 0+ by lattice point-counting"), Dirichlet's S-unit theorem by lattice
    point counting (App. A.4 pp. 562–565), S-local dual lattices (Ex. A.3.1.11 p. 558), units log-lattice (p. 575),
    and a bibliography item on horocycle flow on the space of lattices (p. 933). No lattice gauge theory.
  - "code" (1): bibliography, Tsfasman–Vlăduţ, Algebraic-Geometric Codes (p. 940).
  - "heat kernel" (1): bibliography, Berline–Getzler–Vergne (p. 933).
  - "Ramanujan" (1): bibliography, "The Ramanujan Journal" (p. 936).
  - "Iwasawa" (1): bibliography stub "[Iw] Iwasawa." (p. 937), no title.
  - "quaternion" (2): p. 529, Serre's example of a quaternionic Galois extension of Q with ζ_F(1/2) = 0 (in §14.1 on
    multiplicities); p. 939, bibliography (Omar, Artin L-functions for octic quaternion fields).
  - "gauge" (3): Minkowski "gauge functional" of a convex set (App. C pp. 658, 668, 686). No gauge theory.
  - "Parry", "parity", "colour/coloring/coloured": 0 hits (searched case-insensitively). "self-adjoint" (19):
    multiplication and projection operators, pp. 176–699. "spectral gap": 0.
- Relation to the alpo.ge claim: confirmed unrelated — no hits for Lean, Stepanov, Selmer, theta lift; the method is
  a GL_1 trace formula in Hardy–Sobolev completions (Connes/Meyer lineage), not multiplicities, theta lifts or
  Selmer groups.

## 5. Red flags (referee reading), most serious first

1. **The final theorem is not stated or proved in the body.** Ch. 13 (pp. 521–522) has empty §§13.1–13.2;
   Thm 13.3.1.2 is "Insert statement."; footnote 3 "State and prove the Main Theorems …". GRH appears only as the
   two-page sketch in the introduction (§1.4.2–1.4.5, repeated in §1.8.4–1.8.5), which cites "§5.1" that does not
   exist in that context (p. 29, p. 55).
2. **The global-to-S-local step is missing.** §12.3 "Putting the pieces together: global to S-local deconstruction
   of the geometric kernel" (p. 514) is empty ("Include section."). It is the step that identifies the remnant k_S of
   the W_I-geometric kernel with the S-local kernel k^PW_{S,φ,λ,λ'} whose trace Thm 12.4.1.1 computes. Without it,
   the proof of Thm 12.5.1.1 (p. 520, "By Theorem 12.4.1.1, we further have that ∫k_S equals …") has a gap at its
   centre.
3. **The trace formula is equivalent to the conclusion.** Given the text's own Thm B.4.4.7 (explicit formula over
   all zeros, same geometric side), Thm 12.5.1.1 for one a > 0 is equivalent to the absence of zeros with
   |Re ρ − ½| ≥ a (on the test class). Every step whose value is claimed independent of I = [−a,a] therefore carries
   the full weight of GRH. Those steps are: Thm 11.3.2.1 (one-page proof, "the same method used in the estimates from
   Theorem 10.3.2.1 shows …", p. 496), §12.3 (empty), and Thm 12.4.1.1. (For I = {0}, Connes showed the analogous
   global trace formula is equivalent to RH; the manuscript cites Connes but does not discuss this.)
4. **Where k^spec,I disappears (Thm 11.3.2.1, pp. 495–496).** k^geom = φ(xy^{-1}) − k^spec,I. The proof evaluates the
   truncated piece (α_{k+1}−α_k)k^geom by saying its effect on Schwartz–Bruhat functions "matches the effect of
   convolution". That is what one has for k^geom acting on theta functions (because k^spec annihilates them), but
   the piece is k^geom multiplied by an indicator in one variable, and no argument is given that the truncated
   k^spec still contributes nothing. This is exactly the place where an I-dependent contribution could hide.
5. **Space mismatch a = 1/2 versus the 0-line.** Thm 11.3.2.1 is stated in W_a with a = 1/2 (and any I), but the
   carvings (Thm 11.1.2.1) and orbital nuclearity (Thm 11.2.2.1) it uses are proved on the "0-line" W_0^{s,2}, with
   hypothesis s ≥ 2[F:Q]; Thm 11.3.2.1 assumes only s > 1. The transfer between the two is not written.
6. **Order of limits.** The divisorial limit k → ∞ is controlled only with a one-sided cutoff to C_F^{>1/Λ} at fixed
   Λ (Thm 11.1.2.1, Prop 11.1.1.2); then Λ → ∞ (εΛ = o(1)), Paley–Wiener time Λ_0 or λ' → ∞ (Thms 11.2.1.2, 11.2.1.4),
   and λ, λ' → ∞ in Thm 12.4.1.1. No uniformity is stated that permits these interchanges; the author's own Mertens
   remark (p. 39) is the reason a uniform statement is the crux. Thm 12.4.1.1's proof has footnote 2 (p. 514):
   the cutoff used is not the one defined, "Then study the convergence of the integral in (12.4.1.23)".
7. **Spectral side proof incomplete.** Thm 10.4.2.8 (p. 463), cited for (12.5.1.4), ends "Return here and complete
   proof." (p. 464); Thm 10.2.2.1 (spectral basis on the strip) is a one-line proof by analogy with "Return here."
   (p. 446). Thm 7.4.2.1 is proved by "repeating the calculation from (11.2.2.12)" — a forward reference.
8. **Hypotheses of the main theorem do not match the proof.** Thm 12.5.1.1 assumes φ(C^1) = 0 and does not fix I or
   χ; its proof uses Thm 11.3.2.1, which assumes supp φ ⊂ C_F^{>1} and allows α ≥ 0. The extension from supp ⊂
   [1+ε,∞) to (0,1−ε] and to φ(C^1) = 0 "by a continuity argument" (§1.4.6 p. 30) is not in the proof. With α = 0 the
   interior strip is empty and the formula as stated would assert the Weil side equals the pole terms alone, which is
   false (zeros on the line exist); so the statement needs α > 0, not said. Thm 13.3.1.1 (p. 522) restates the trace
   formula with a different spectral side (σ = 1/2 only, multiplicity capped at [F:Q]) and a codimension-[F:Q] test
   class, with footnote "Correct statement."; the letter (p. 37) says the a = 0 version cannot be proved.
9. **Volume of unfinished text.** 43 author to-do footnotes (list above), plus "the right side should be
   double-checked" in the explicit formula (p. 623) and in-body sentences "here I am omitting several items … We are
   going to omit all of this" (p. 51 and p. 494, the latter inside Ch. 11). Front matter (p. 6): "several glitches".
10. Def. 10.4.3.7 (p. 473), the definition of the global spectral and geometric kernels, uses an undefined "b" in the
    weight and an unspecified kernel k(x,y) (from an earlier theorem); minor but it is the definition on which
    (12.5.1.4) rests.

Things I checked that look fine as far as read: Thm 12.1.1.2 (Brislawn adaptation), Thm 12.1.1.3 (the diagonal mass
of k^geom is −spectral when φ(1) = 0 — true by construction), Props 12.2.2.2 and 12.2.2.4 (measure theory), Thm
7.1.3.2 (polar multiplicities), the continuity of point evaluations only on the strip (stated, elementary).

## 6. Not read

Read in full: pp. 1–58 (contents, front matter, Ch. 1 entire, start of Ch. 2); pp. 475–524 (Ch. 11 except §11.1.1
skimmed and §11.2.0–11.2.2 proofs; Ch. 12 entire; Ch. 13 entire; start of Ch. 14).
Read in part (statements, sometimes proofs): pp. 304 (Thm 6.3.2.1 statement), 324–327 (Thms 7.1.3.2, 7.1.4.2), 367–368
(Thm 7.4.2.1), 372, 379 (Cor 7.5.0.3), 445–447 (Thm 10.2.2.1, Prop 10.2.2.2, Cor 10.2.2.3), 463–466 (Thm 10.4.2.8 and
§10.4.3 start), 473 (Def 10.4.3.7), 623 (Thm B.4.4.7 statement).
Listed by numbered-statement titles only: Ch. 2–9 (pp. 57–432), App. B (pp. 587–654).
Not read at all: pp. 59–303 apart from statement titles; 305–323; 328–366; 369–371; 373–378; 380–444; 448–462;
467–472; 525–940 (rest of Ch. 14 incl. §14.3 higher rank, App. A, B except B.4.4.7 statement, C, D, E, bibliography
except keyword hits).
