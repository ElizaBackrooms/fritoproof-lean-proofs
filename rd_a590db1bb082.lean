-- proofminer contest5 reduction rd_a590db1bb082 on lm_c3730bcbc8a4, verified
theorem main : Isle.Stmt.L_6c43c8dae11e → Isle.Stmt.L_7c0903247304 → Isle.Stmt.L_682932cc951a → Isle.Stmt.L_c3730bcbc8a4 := by
  intro c1 c2 c3
  intro x h1 h2
  by_cases hc0 : x < 2513
  · exact c1 x (by omega) (by omega)
  by_cases hc1 : x < 2534
  · exact c2 x (by omega) (by omega)
  exact c3 x (by omega) (by omega)
