-- proofminer contest5 reduction rd_01f917c3dd04 on lm_6a5bad1a6b3b, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_6a5bad1a6b3b := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
