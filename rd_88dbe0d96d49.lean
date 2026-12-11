theorem main : Isle.Stmt.L_f35cd3508b02 → Isle.Stmt.L_663a6d841be5 → Isle.Stmt.L_2a715692b420 := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 2264
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
