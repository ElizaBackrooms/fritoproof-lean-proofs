theorem main : Isle.Stmt.L_8e1c15d8afc8 → Isle.Stmt.L_c83be185d0b4 → Isle.Stmt.L_c72fa33d8c1e := by
  intro h1 h2 h
  obtain ⟨c, hc, hs, hd⟩ := h
  by_cases h99 : c.size ≤ 99
  · obtain ⟨d, hd1, hd2, hd3, -⟩ := h1 ⟨c, hc, h99, hd⟩
    exact ⟨d, hd1, hd2, hd3⟩
  · obtain ⟨d, hd1, hd2, hd3, -⟩ := h2 ⟨c, hc, hs, by omega, hd⟩
    exact ⟨d, hd1, hd2, hd3⟩
