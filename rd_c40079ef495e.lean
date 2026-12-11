theorem main : Isle.Stmt.L_244096a75b49 → Isle.Stmt.L_87e99cfb1b0c → Isle.Stmt.L_c8c8f35bd31e → Isle.Stmt.L_720bcc1fd9e7 → Isle.Stmt.L_86ad808090ba := by
  intro h1 h2 h3 h4
  unfold Isle.Stmt.L_86ad808090ba
  intro x hx1 hx2 l hl
  by_cases h : x < 256
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 1536
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 2816
      · exact h3 x (by omega) h l hl
      ·
        exact h4 x (by omega) (by omega) l hl
