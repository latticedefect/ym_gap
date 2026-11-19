set_option maxRecDepth 100000 in
lemma rootsL_spec_0 : ∀ N ∈ rootsL 0, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_1 : ∀ N ∈ rootsL 1, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_2 : ∀ N ∈ rootsL 2, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_3 : ∀ N ∈ rootsL 3, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_4 : ∀ N ∈ rootsL 4, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel
set_option maxRecDepth 100000 in
lemma rootsL_spec_5 : ∀ N ∈ rootsL 5, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by decide +kernel

/-- Each root has distinct plaquettes, seven or nine of them. -/
theorem rootsL_spec : ∀ k : Fin 6, ∀ N ∈ rootsL k, N.Nodup ∧ (N.length = 7 ∨ N.length = 9) := by
  intro k
  fin_cases k
  · exact rootsL_spec_0
  · exact rootsL_spec_1
  · exact rootsL_spec_2
  · exact rootsL_spec_3
  · exact rootsL_spec_4
  · exact rootsL_spec_5

/-- Whether a list holds one of the roots of the plane. -/
def holdsRoot (k : Fin 6) (Q : List Face) : Bool := (rootsL k).any fun N => N.all fun g => inFaces g Q

/-- One step of the search. -/
lemma allClosed_step {A : List Link} {P : List Face} {u : Link} (hd : deficient A P = some u) (cap n : ℕ)
    (hcap : ¬ cap * (n + 1) < (uncov A P).length) :
    allClosed A cap (n + 1) P = (around u).flatMap fun f => if inFaces f P then [] else allClosed A cap n (f :: P) := by
  simp only [allClosed]
  rw [if_neg hcap, hd]

/-- **The certificate below `P`**: every list the search returns from `P`, to depth `n`, holds a root. -/
def Cert (k : Fin 6) (n : ℕ) (P : List Face) : Prop :=
  ∀ Q ∈ allClosed ((coarseLoop k).map Prod.fst) (capOf k) n P, holdsRoot k Q = true

instance (k : Fin 6) (n : ℕ) (P : List Face) : Decidable (Cert k n P) := by unfold Cert; infer_instance

/-- The certificate passes up one step of the search. -/
lemma cert_step (k : Fin 6) (n : ℕ) (P : List Face) (u : Link)
    (hd : deficient ((coarseLoop k).map Prod.fst) P = some u)
    (hcap : ¬ capOf k * (n + 1) < (uncov ((coarseLoop k).map Prod.fst) P).length)
    (h : ∀ f ∈ around u, inFaces f P = false → Cert k n (f :: P)) : Cert k (n + 1) P := by
  intro Q hQ
  rw [allClosed_step hd (capOf k) n hcap] at hQ
  obtain ⟨f, hf, hQf⟩ := List.mem_flatMap.mp hQ
  cases hin : inFaces f P
  · rw [hin] at hQf
    exact h f hf hin Q hQf
  · rw [hin] at hQf
    simp at hQf

