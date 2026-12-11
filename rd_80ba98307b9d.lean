theorem main : Isle.Stmt.L_d119f1c7c5ad → Isle.Stmt.L_73c629fe8927 → Isle.Stmt.L_5d478518521c := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 1564
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
