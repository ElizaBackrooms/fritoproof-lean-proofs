-- proofminer contest5 reduction rd_eea425cf41c8 on lm_af90e47b8137, verified
theorem main : Isle.Stmt.L_f4abe642f4aa → Isle.Stmt.L_b6d1a1f38f3e → Isle.Stmt.L_57696a48d738 → Isle.Stmt.L_af90e47b8137 := by
  intro c1 c2 c3
  intro x h1 h2
  by_cases hc0 : x < 1915
  · exact c1 x (by omega) (by omega)
  by_cases hc1 : x < 1960
  · exact c2 x (by omega) (by omega)
  exact c3 x (by omega) (by omega)
