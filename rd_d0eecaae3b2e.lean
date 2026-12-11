-- proofminer contest5 reduction rd_d0eecaae3b2e on lm_ea70b51fa5b1, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_ea70b51fa5b1 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
