import YMGap.FormCertificate
import YMGap.KreinPencil

/-!
# A certificate for the pole-paid pencil is the one-scale inequality (2026-11-22)

Tom, 2026-11-22: "Yes, port it" (the quadratic-form certificate engine of the Navier–Stokes formalization,
`FormCertificate`).

## What is here

* `paidPencil V ℓ w u = pencil V ℓ w u + (1 − w²) |⟪Ω, u⟫|²`: the pole-paid pencil of `KreinPencil`, nonnegative
  everywhere exactly when the one-scale inequality holds (`KreinPencil.contractsAt_iff_pencil_paid`). The vacuum is
  the one direction the term `(1 − w²) |⟪Ω, u⟫|²` pays for: at `u = Ω` the pencil is `w² − 1 < 0` and the payment is
  `1 − w²`, so `paidPencil Ω = 0`, the base point `Q v₀ ≤ 0` that a signed state certificate asks for.
* `paidPencil_omega`: `paidPencil V ℓ w Ω = 0`.
* **`contractsAt_of_certificate`**: a signed state certificate (`FormCertificate.SignedStateCertificate`) for the
  pole-paid pencil gives `ContractsAt V ℓ w`.

## What it does not do

No certificate is given. On the chamber of a phase the states are infinite-dimensional, and a certificate needs a
finite form below the pencil along finitely many coordinates of the state: the reduction that the Navier–Stokes proof
does by hand for its operator (high modes by explicit estimates, finitely many low modes in the form). For the
transfer step that reduction is not written; at a finite lattice with a finite gauge group the slice is finite and
the reduction is the identity.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open scoped NNReal InnerProductSpace

namespace PencilCertificate

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The pole-paid pencil**: the pencil of `KreinPencil` with the vacuum's direction paid for. -/
def paidPencil (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) (u : V.H) : ℝ :=
  pencil V ℓ w u + (1 - w ^ 2) * ‖inner ℂ V.omega u‖ ^ 2

/-- The base point: the pole-paid pencil vanishes at the vacuum. -/
theorem paidPencil_omega (hb : S.Basic) (ℓ : ℝ≥0) (w : ℝ) : paidPencil V ℓ w V.omega = 0 := by
  rw [paidPencil, pencil_omega hb, inner_omega_omega hb]
  simp

/-- **A signed state certificate for the pole-paid pencil gives the one-scale inequality.** -/
theorem contractsAt_of_certificate (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w)
    (Cert : FormCertificate.SignedStateCertificate V.H)
    (hC : FormCertificate.IsSignedStateCertificate (paidPencil V ℓ w) Cert) : ContractsAt V ℓ w :=
  (contractsAt_iff_pencil_paid hb hw).mpr
    (FormCertificate.stateCertificateNonneg V.H (paidPencil V ℓ w) Cert hC)

end PencilCertificate

end YangMills
