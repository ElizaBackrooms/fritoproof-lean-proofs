-- proofminer contest5 reduction rd_26693751af74 on lm_db9ad1dd4540, verified
theorem main : Isle.Stmt.L_5e9c77e7846f → Isle.Stmt.L_0ff36900c75e → Isle.Stmt.L_db9ad1dd4540 := by
  intro c1 c2
  intro x h1 h2
  by_cases hc0 : x < 4080
  · exact c1 x (by omega) (by omega)
  exact c2 x (by omega) (by omega)
