-- proofminer contest5 reduction rd_b75991452d60 on lm_0bb636d5898b, verified
theorem main : Isle.Stmt.L_85ef7704cb65 → Isle.Stmt.L_0159e33d079e → Isle.Stmt.L_0bb636d5898b := by
  intro c1 c2
  intro x h1 h2
  by_cases hc0 : x < 1963
  · exact c1 x (by omega) (by omega)
  exact c2 x (by omega) (by omega)
