-- proofminer contest5 reduction rd_72c3588f3815 on lm_12c91dbd42fb, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_12c91dbd42fb := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
