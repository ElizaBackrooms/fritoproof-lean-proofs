-- proofminer contest5 reduction rd_2021aeb557ec on lm_80e32bedf0c5, verified
theorem main : Isle.Stmt.L_b88495059808 → Isle.Stmt.L_80e32bedf0c5 := by
  intro c1
  intro x h1 h2
  exact c1 x (by omega) (by omega)
