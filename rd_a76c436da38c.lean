theorem main : Isle.Stmt.L_80e32bedf0c5 → Isle.Stmt.L_1c8d86973d12 → Isle.Stmt.L_d4ddeee982f0 := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 2922
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
