-- proofminer contest5 reduction rd_410cf8030ac2 on lm_264e4ae94282, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_264e4ae94282 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
