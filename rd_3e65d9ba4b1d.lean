-- proofminer contest5 reduction rd_3e65d9ba4b1d on lm_a1535c5019b6, verified
theorem main : Isle.Stmt.L_56d1abc85b01 → Isle.Stmt.L_e61c8e07f30f → Isle.Stmt.L_a1535c5019b6 := by
  intro c1 c2
  intro x h1 h2
  by_cases hc0 : x < 3749
  · exact c1 x (by omega) (by omega)
  exact c2 x (by omega) (by omega)
