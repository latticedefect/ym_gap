# Draft: note to Martin Peev and Akshunna Dogra (4D_Wilson_Loop_RG). NOT SENT.

Subject: Your open items, and some Lean we can share

Martin, Akshunna,

I've been reading WILSON_FIRST_RG_STEP_V5 and the "Towards the Next Step" remark. I think we're working on two halves of the same problem, and some of what we've already proved in Lean sits right on your open items.

You're building the ultraviolet side. We've been attacking the gap. Our Lean (about 11,900 checked theorems) is built on the OpenAI Yang-Mills submission and its lattice, so the objects are yours too: the Wilson measure on periodic tori, Haar, the transfer matrix.

Your last open row, decay of connected two-loop correlations. We have proved doors from clustering of the constructed theory, or from Gram bounds on windows of time, to the mass-gap statement itself. If your construction gets that decay uniformly, the last mile is already formalised (with a translation from your Wilson-loop correlations to the constructed Schwinger functions, which I'd want to work out with you).

Your item (c), a threshold that doesn't depend on k. Same wall we hit: the loss at each block has to be summable or absorbed into the next step, or the product of the per-scale factors goes to zero. The bookkeeping for a lossy block is in our Lean, with the doors that use it.

And as a base: the gap and clustering for |β| < 0.0039, the area law, and the decay of the doubling defects for β < log(19/17)/2, all checked.

The repo is private for now, but I'm happy to give you access, or port the statements you'd actually use to your pin (you're on Lean 4.36, we're on 4.32).

Would 30 minutes next week work to see which of these is useful to you?

Tom

---

## For Tom (not to send): what each line points to, checked 2026-11-26

* **Their open items.** README progress table: "Decay of connected two-loop correlations: Open"; "Full-sequence continuum
  limits: Not established". V5 Remark "Content of the Conjecture and What a Proof Needs", item (c): for a threshold
  independent of k the far-history defect "must be shown to be a perimeter-local correction, absorbed in δm₂ and z₂ at
  the next step". Their conjecture's remainder is C[(k+2)τ² + n_C e^{−cπ*²}], growing with k.
* **"about 11,900 checked theorems".** `dag/` regenerated today: 11,878 theorems (`f6773fe`).
* **The doors from clustering and windows.** PLAN R5: `_of_four_inputs`, `_of_euclidean`, `_of_vectors`,
  `_of_constructed`, open input `ClusteringInput` with `TransferInput`. R5ʷ: `WindowGap.jointExistenceWithGap_of_windowGap`
  ("Gram bounds on windows of time give the mass gap"), open input `WindowGap.WindowGapInput`. Both end at
  `YangMills.JointExistenceWithGap`. They are conditional theorems; the inputs are the gap again.
* **The lossy-block bookkeeping.** `FoldBlock.RatioCompressionCorrAt`, `FoldBlock.ratio_down_corr`,
  `FoldBlock.sliceGapAt_of_foldCorr` (a relative loss η_m per block with ∏(1 − η_j) ≥ ρ > 0 keeps the gap ρδ₀).
* **Strong coupling.** PLAN R6: the gap and clustering for |β| < 0.0039 (`LimitGap`, `SpectralGap`, `Clustering`,
  `TimeClustering`); the area law (`StrongAnimals`); the doubling and time defects decay for β < log(19/17)/2 ≈ 0.0556,
  every gauge group (`WilsonFlip.doublingDefect_decays_flip`, `WilsonFlip.timeDefect_decays_flip`).
* **Pins.** Theirs: `LEAN/CoreLean/lean-toolchain` = `leanprover/lean4:v4.36.0` (691 `.lean` files in the repo tree).
  Ours: Lean 4.32.0, Mathlib `81a5d25` (CLAUDE.md).
* **Caveats to keep in mind.** ym_gap is private (`latticedefect/ym_gap`); sharing it is your call. Their README says
  most of their mathematics is LLM-generated and not yet verified by them. The OpenAI submission is the base of our
  terminal; check before naming it in anything public that they're comfortable with it being referenced.
* **Voice.** Clean (first contact), no em dashes, Canadian spelling, one ask (a 30-minute call).
