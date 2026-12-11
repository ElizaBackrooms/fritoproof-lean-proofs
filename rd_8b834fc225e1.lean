theorem main : Isle.Stmt.L_aa75768a341a → Isle.Stmt.L_c275baf41e5e → Isle.Stmt.L_b3ac5c137121 := by
  intro h1 h2
  unfold Isle.Stmt.L_b3ac5c137121
  intro x hx1 hx2 l hl
  by_cases h : x < 3776
  · exact h1 x (by omega) h l hl
  ·
    exact h2 x (by omega) (by omega) l hl
