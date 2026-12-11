-- proofminer contest5 reduction rd_d357e3f44813 on lm_12d3259810af, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_12d3259810af := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
