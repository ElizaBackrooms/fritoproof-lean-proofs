theorem main : Isle.Stmt.L_d21b7761a2ee := by
  unfold Isle.Stmt.L_d21b7761a2ee
  intro x h1 h2
  by_cases hc2762 : x < 2762
  · exact Isle.Lib.L_76b92b37082e x (by omega) (by omega)
  exact Isle.Lib.L_4b44932a2f12 x (by omega) (by omega)
