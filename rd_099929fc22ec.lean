theorem main : Isle.Stmt.L_f35cd3508b02 → Isle.Stmt.L_663a6d841be5 → Isle.Stmt.L_8daa42543bc5 → Isle.Stmt.L_f8da475a2014 → Isle.Stmt.L_f359b8853031 → Isle.Stmt.L_281ce4b8fafb := by
  intro h1 h2 h3 h4 h5
  unfold Isle.Stmt.L_281ce4b8fafb
  intro x hx1 hx2 l hl
  by_cases h : x < 2264
  · exact h1 x (by omega) h l hl
  ·
    by_cases h : x < 2288
    · exact h2 x (by omega) h l hl
    ·
      by_cases h : x < 2312
      · exact h3 x (by omega) h l hl
      ·
        by_cases h : x < 2336
        · exact h4 x (by omega) h l hl
        ·
          exact h5 x (by omega) (by omega) l hl
