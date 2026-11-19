theorem cert : ∀ k : Fin 6, Cert k 9 [] := by
  intro k
  fin_cases k
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5

/-- **Every set of at most nine plaquettes closed on the coarse loop holds one of the roots.** -/
theorem closed_holds_root (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) (h9 : C.card ≤ 9) :
    ∃ N ∈ rootsL k, N.toFinset ⊆ C := by
  have hs := searched7 k
  obtain ⟨Q, hQ, hQC⟩ := allClosed_complete (coarseLoop_nodup k) hs.1 9 [] List.nodup_nil C (by simp) h.1 h.2
    (by simpa using h9)
  have hh := cert k Q hQ
  unfold holdsRoot at hh
  obtain ⟨N, hN, hNQ⟩ := List.any_eq_true.mp hh
  refine ⟨N, hN, fun g hg => hQC g (inFaces_iff.mp (List.all_eq_true.mp hNQ g (List.mem_toFinset.mp hg)))⟩

end YangMills.ClosedNine
