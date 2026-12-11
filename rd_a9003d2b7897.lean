-- proofminer contest5 reduction rd_a9003d2b7897 on lm_715ddd87fadb, verified
theorem main : Isle.Stmt.L_66865f6ca2f0 → Isle.Stmt.L_88fcbf225a71 → Isle.Stmt.L_715ddd87fadb := by
  intro c1 c2
  intro x h1 h2
  by_cases hc0 : x < 2128
  · exact c1 x (by omega) (by omega)
  exact c2 x (by omega) (by omega)
