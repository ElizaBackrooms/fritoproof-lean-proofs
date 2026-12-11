theorem main : ¬ Isle.Stmt.L_2a508a7416a2 := by
  unfold Isle.Stmt.L_2a508a7416a2
  intro h
  rcases h with ⟨c, hc, hs, hd⟩
  exact Isle.Lib.L_b47cfa480bd9 ⟨c, hc, hd⟩
