theorem main : Isle.Stmt.L_3514bf0c6479 := by
  unfold Isle.Stmt.L_3514bf0c6479
  intro c hwf hxor hlen houts
  unfold IsleDefs.SLP.computesLinear
  simp [hwf, hxor, hlen, houts]
