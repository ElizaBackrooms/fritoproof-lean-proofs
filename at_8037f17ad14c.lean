theorem main : ¬ Isle.Stmt.L_22bca70af709 := by
  unfold Isle.Stmt.L_22bca70af709
  intro h
  obtain ⟨c2, hcomp, hsize, hdepth⟩ := h 0 (fun _ => 0) ⟨[], []⟩ (by decide) (by decide)
  unfold IsleDefs.SLP.computesLinear at hcomp
  simp only [Bool.and_eq_true, beq_iff_eq] at hcomp
  obtain ⟨⟨⟨hwf, _⟩, _⟩, _⟩ := hcomp
  unfold IsleDefs.SLP.wellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨hgates, _⟩ := hwf
  cases hg : c2.gates with
  | nil =>
      simp [IsleDefs.SLP.size, hg] at hsize
  | cons g gs =>
      rw [hg] at hgates
      simp [IsleDefs.SLP.gatesOk] at hgates
