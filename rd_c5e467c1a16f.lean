theorem main : Isle.Stmt.L_b27aa787fcf9 → Isle.Stmt.L_2da40fa659fc → Isle.Stmt.L_a30199ffacf8 → Isle.Stmt.L_5d04a40797da → Isle.Stmt.L_cd1a4aee75f5 → Isle.Stmt.L_0ccea27655fd → Isle.Stmt.L_ec5d2b9c9999 → Isle.Stmt.L_f2f15473d386 → Isle.Stmt.L_91dbdd9d3f6b := by
  intro c1 c2 c3 c4 c5 c6 c7 c8
  intro x h1 h2
  by_cases hc0 : x < 1576
  · exact c1 x (by omega) (by omega)
  by_cases hc1 : x < 1616
  · exact c2 x (by omega) (by omega)
  by_cases hc2 : x < 1656
  · exact c3 x (by omega) (by omega)
  by_cases hc3 : x < 1696
  · exact c4 x (by omega) (by omega)
  by_cases hc4 : x < 1736
  · exact c5 x (by omega) (by omega)
  by_cases hc5 : x < 1776
  · exact c6 x (by omega) (by omega)
  by_cases hc6 : x < 1816
  · exact c7 x (by omega) (by omega)
  exact c8 x (by omega) (by omega)
