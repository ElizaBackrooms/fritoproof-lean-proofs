-- proofminer contest5 reduction rd_be28f973d2a4 on lm_8c4e967d3866, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_8c4e967d3866 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
