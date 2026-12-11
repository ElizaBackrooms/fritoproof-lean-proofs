-- proofminer contest5 reduction rd_0209234cd4f1 on lm_9f77aa587fdc, verified
theorem main : Isle.Stmt.L_c8c8f35bd31e → Isle.Stmt.L_9f77aa587fdc := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
