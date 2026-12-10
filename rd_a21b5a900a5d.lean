theorem main : Isle.Stmt.L_755f009c8af3 → Isle.Stmt.L_3a9acdcc59ef → Isle.Stmt.L_c52ee7f995ef := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 2681
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
