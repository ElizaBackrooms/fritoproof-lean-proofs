theorem main : Isle.Stmt.L_a87ac6ed7d0c → Isle.Stmt.L_54244f01ac0c → Isle.Stmt.L_775ab31def53 := by
  intro h1 h2 x hx1 hx2 l hl
  by_cases c1 : x < 2735
  · exact h1 x (by omega) (by omega) l hl
  · exact h2 x (by omega) (by omega) l hl
