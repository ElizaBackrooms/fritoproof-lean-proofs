-- proofminer contest5 reduction rd_61e0d8b80c24 on lm_241222e7c957, verified
theorem main : Isle.Stmt.L_17bb3e0e9566 → Isle.Stmt.L_241222e7c957 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
