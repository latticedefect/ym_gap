**With the twist kept** (Tom: "well maybe the other session is wronge did you try and fix it", "they may have lost
the twist"; `TwistKept`, receipts in `scratch_twistkept/`). The plain torus sums over the electric-flux sectors of
the `ℤ/2` field, and that sum is the constant. Keep the twist: `Zt n y h = ∑_s y^{|coc h + d1 s|}` is the torus
twisted by the flux `h` (`coc h` the co-tori, `torus_dot_coc`), and `ZK n y = (1/8) ∑_{k ∈ (ℤ/2)³} Zt n y (tsTwist k)`,
the average over the eight twists in the planes through the time axis, is the sector of electric flux zero. A twist
in a plane `q` lands every field of its coset in the odd-flux set of `q` (`coset_odd`), so by Peierls and
`Zs ≥ 2^{V+3} Peven · closedSum` (`Zs_ge`, from Kramers–Wannier) it costs `Zt ≤ (G/Peven) Zs`, whatever `n`
(`Zt_le_Zs`); hence `Zs/8 ≤ ZK ≤ (Zs/8)(1 + 7Gs/Peven)` (`ZK_ge`, `ZK_le`). The factor `1/8` removes exactly the
`(15/16) log 8` of `vacuum_bound`: with `dDual` the defect of the dual field at `r = (1 − y)/(1 + y)`,
`dDual + log Peven(n) − log(1 + 7Gs(2n)/Peven(2n))/16 ≤ dK ≤ dDual + log(1 + 7Gs(n)/Peven(n)) − log Peven(2n)/16`
(`twistKept_defect_ge`, `twistKept_defect_le`, with `plain_defect_le` the mirror of `vacuum_bound`). The Peierls terms
fall with the side: the proof of `G_le` without its last step gives `G ≤ 2n⁴(Cy)^{n²}` (`G_le_decay`), so
`Peven ≥ 1 − 12n⁴(Cy)^{n²}` (`Peven_ge_decay`) and `twistKept_defect_le_decay`. So `TwoComponent` refutes the start of
the plain torus; with the twist kept, the `ℤ/2` component asks only the start of the dual `ℤ/2` field at strong
coupling `β* ≈ e^{−2β}`, which is open here (no cluster expansion for this field). Not built: the twisted torus of
`SO(3) × ℤ/2` as `Z_{SO(3)⊕1₄} · Zt` (the twisted `partition_eq₂`), and a door from a twist-kept start.

**The 64 flux classes are `TwistFano`'s twists** (Tom: "it's the plaquettes gluing and twisting here as well, same
thing, if you want to make that connection"; `Z2FluxFano`, receipts in `scratch_z2fano/`). `planeEquiv : Fin 6 ≃
PlaqAxes` carries `TwistFano`'s planes to `Z2Torus`'s with the same vectors (`planeVec_eq`); `Z2Count`'s `compQ` is the
complement through `ℓ` (`faceVec_add_compQ`, `add_eq_ell_iff`), and on their lattice the co-torus of a plane is the
coordinate torus of the complementary plane read through the duality of faces (`cotorus_eq_dual`); two coordinate tori
meet in one face exactly when complementary (`dual_torus_meet`). The 64 classes are the twist sectors of order two
(`fluxEquiv`, `flux_cyc`), and `κ` is the quadratic refinement of their intersection pairing (`kappa_eq`,
`intersection`, `kappa_add`, `kappa_planeFlux`). The eight twists averaged in `TwistKept.ZK` are the colour sectors of
`TwistFano` at `j = 0`: a sum over them is a sum over the colour sets (`sum_timeTwists`), their Fano labels are `0` and
the seven Fano points (`fluxVec_timeFlux`, `time_fano_points`, `time_line`), the colours have even `κ` and each pairs
oddly with its anticolour, the complementary spatial plane (`kappa_timeFlux`, `kappa_anticolour`); averaging the `ℤ/2`
character over them projects onto zero flux through the three time tori (`sum_sgn_time`). `AllEven` is the untwisted
sector (`allEven_iff`). Not done: the weights of the sectors in this language; the other three stars; a map from
`TwistFano.xsheetTwist` to `cotorus`.
