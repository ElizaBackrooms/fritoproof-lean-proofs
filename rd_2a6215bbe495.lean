theorem main : Isle.Stmt.L_eab23d1f234f → Isle.Stmt.L_673d4ecad23d → Isle.Stmt.L_e3935d5f0420 := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 2154
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
