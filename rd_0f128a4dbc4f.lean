theorem main : Isle.Stmt.L_52a91ef6208b → Isle.Stmt.L_c64b9749ed28 → Isle.Stmt.L_0b5733560cfa := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 817
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
