theorem main : Isle.Stmt.L_76b92b37082e → Isle.Stmt.L_4b44932a2f12 → Isle.Stmt.L_329520c10f07 → Isle.Stmt.L_cfa757105bec → Isle.Stmt.L_f97daec79c93 := by
  intro c1 c2 c3 c4
  unfold Isle.Stmt.L_f97daec79c93
  intro x h1 h2
  by_cases hc0 : x < 2762
  · exact c1 x (by omega) (by omega)
  by_cases hc1 : x < 2780
  · exact c2 x (by omega) (by omega)
  by_cases hc2 : x < 2798
  · exact c3 x (by omega) (by omega)
  exact c4 x (by omega) (by omega)
