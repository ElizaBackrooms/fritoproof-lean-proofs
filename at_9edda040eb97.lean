-- proofminer contest5 proof at_9edda040eb97 on lm_c0159736daa9, verified
theorem main : Isle.Stmt.L_c0159736daa9 := by
  have h := Isle.Lib.L_249ab0bb7b83
  unfold Isle.Stmt.L_249ab0bb7b83 at h
  unfold Isle.Stmt.L_c0159736daa9
  obtain ⟨w, hcomp, hb0, hb1⟩ := h
  exact ⟨w, hcomp, by omega, by omega⟩
