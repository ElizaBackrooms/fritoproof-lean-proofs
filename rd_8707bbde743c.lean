theorem main : Isle.Stmt.L_f5b3fe5a7a62 → Isle.Stmt.L_efaa3c1e5dca → Isle.Stmt.L_0764d8f8a935 → Isle.Stmt.L_c8c8f35bd31e := by
  intro h1 h2 h3
  unfold Isle.Stmt.L_c8c8f35bd31e
  intro x hx1 hx2 l hl
  by_cases h : x < 2176
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 2240
    · exact h2 x (by omega) h l hl
    ·
      exact h3 x (by omega) (by omega) l hl
