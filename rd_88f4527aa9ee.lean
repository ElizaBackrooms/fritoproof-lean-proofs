theorem main : Isle.Stmt.L_244096a75b49 → Isle.Stmt.L_06b80f39c46a → Isle.Stmt.L_86ad808090ba := by
  intro h1 h2
  unfold Isle.Stmt.L_86ad808090ba
  intro x hx1 hx2 l hl
  by_cases h : x < 256
  · exact h1 x (by omega) h l hl
  ·
    exact h2 x (by omega) (by omega) l hl
