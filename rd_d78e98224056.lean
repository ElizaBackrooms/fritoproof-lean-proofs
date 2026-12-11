-- proofminer contest5 reduction rd_d78e98224056 on lm_38bc82100597, verified
theorem main : Isle.Stmt.L_e3dbc7c3e0a1 → Isle.Stmt.L_38bc82100597 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
