theorem h00000000015 (a b : Bool) (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
      cases b with
      | false => cases h
      | true => exact ⟨rfl, rfl⟩

theorem h00000000016 (a b : Bool) (h : a = true ∧ b = true) :
    (a && b) = true := by
  rw [h.1, h.2]
  rfl

theorem h00000000000 {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa using ih (i := i) (by simpa using hi)

theorem h00000000001 {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  induction xs with
  | nil => rfl
  | cons y xs ih => simpa using ih

theorem h00000000002 {α : Type} (xs ys : List α) (i : Nat) (d : α) :
    (xs ++ ys).getD (xs.length + i) d = ys.getD i d := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
      have h : (y :: xs).length + i = (xs.length + i) + 1 := by
        simp [Nat.add_assoc, Nat.add_comm]
      rw [h]
      simpa using ih

theorem h00000000003 {α β : Type} (xs : List α) (g : α → β) (i : Nat)
    (d : α) (e : β) (hi : i < xs.length) :
    (xs.map g).getD i e = g (xs.getD i d) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa using ih (i := i) (by simpa using hi)

theorem h00000000004 {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : xs.getD i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          have h := ih (i := i) (by simpa using hi)
          simpa using List.mem_cons_of_mem x h

theorem h00000000005 (n i : Nat) (x d : Nat) (hi : i < n) :
    (List.replicate n x).getD i d = x := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [List.replicate_succ] using ih (i := i) (by omega)

theorem h00000000006 {α β : Type} (f : List α → β → List α)
    (hf : ∀ xs b, ∃ x, f xs b = xs ++ [x]) :
    ∀ (bs : List β) (xs : List α),
      (bs.foldl f xs).length = xs.length + bs.length := by
  intro bs
  induction bs with
  | nil => intro xs; simp
  | cons b bs ih =>
      intro xs
      obtain ⟨x, hx⟩ := hf xs b
      simp only [List.foldl_cons, hx]
      rw [ih]
      simp [List.length_append]
      omega

theorem h00000000007 {α β : Type} (f : List α → β → List α)
    (hf : ∀ xs b, ∃ x, f xs b = xs ++ [x]) :
    ∀ (bs : List β) (xs : List α) (i : Nat) (d : α),
      i < xs.length → (bs.foldl f xs).getD i d = xs.getD i d := by
  intro bs
  induction bs with
  | nil => intro xs i d hi; simp
  | cons b bs ih =>
      intro xs i d hi
      obtain ⟨x, hx⟩ := hf xs b
      simp only [List.foldl_cons, hx]
      rw [ih (xs ++ [x]) i d (by simp [List.length_append]; omega)]
      exact h00000000000 xs [x] i d hi

theorem h00000000008 (ins : List Nat) (full : Nat)
    (gs : List IsleDefs.Gate) :
    (IsleDefs.SLP.wires ins full gs).length = ins.length + gs.length := by
  refine h00000000006 _ ?_ gs ins
  intro xs g
  obtain ⟨op, a, b⟩ := g
  cases op with
  | xor => exact ⟨xs.getD a 0 ^^^ xs.getD b 0, rfl⟩
  | xnor => exact ⟨(xs.getD a 0 ^^^ xs.getD b 0) ^^^ full, rfl⟩
  | and => exact ⟨xs.getD a 0 &&& xs.getD b 0, rfl⟩

theorem h00000000009 (ins : List Nat) (full : Nat)
    (gs : List IsleDefs.Gate) (i : Nat) (hi : i < ins.length) :
    (IsleDefs.SLP.wires ins full gs).getD i 0 = ins.getD i 0 := by
  refine h00000000007 _ ?_ gs ins i 0 hi
  intro xs g
  obtain ⟨op, a, b⟩ := g
  cases op with
  | xor => exact ⟨xs.getD a 0 ^^^ xs.getD b 0, rfl⟩
  | xnor => exact ⟨(xs.getD a 0 ^^^ xs.getD b 0) ^^^ full, rfl⟩
  | and => exact ⟨xs.getD a 0 &&& xs.getD b 0, rfl⟩

theorem h0000000000a (ins : List Nat) (full : Nat)
    (gs1 gs2 : List IsleDefs.Gate) :
    IsleDefs.SLP.wires ins full (gs1 ++ gs2) =
      IsleDefs.SLP.wires (IsleDefs.SLP.wires ins full gs1) full gs2 :=
  List.foldl_append

theorem h0000000000b (n : Nat) (gs : List IsleDefs.Gate) :
    (IsleDefs.SLP.depths n gs).length = n + gs.length := by
  have h := h00000000006
    (fun ds g => ds ++ [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
    (fun xs g => ⟨max (xs.getD g.a 0) (xs.getD g.b 0) + 1, rfl⟩)
    gs (List.replicate n 0)
  rw [List.length_replicate] at h
  exact h

theorem h0000000000c (n : Nat) (gs : List IsleDefs.Gate)
    (i : Nat) (hi : i < n) :
    (IsleDefs.SLP.depths n gs).getD i 0 = 0 := by
  have h := h00000000007
    (fun ds g => ds ++ [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
    (fun xs g => ⟨max (xs.getD g.a 0) (xs.getD g.b 0) + 1, rfl⟩)
    gs (List.replicate n 0) i 0
    (by rw [List.length_replicate]; exact hi)
  rw [h00000000005 n i 0 0 hi] at h
  exact h

theorem h0000000000d (n k : Nat) (gs1 gs2 : List IsleDefs.Gate) :
    IsleDefs.SLP.gatesOk n k (gs1 ++ gs2) =
      (IsleDefs.SLP.gatesOk n k gs1 &&
        IsleDefs.SLP.gatesOk n (k + gs1.length) gs2) := by
  induction gs1 generalizing k with
  | nil => rfl
  | cons g gs ih =>
      have hlen : k + (g :: gs).length = (k + 1) + gs.length := by
        simp; omega
      show (decide (g.a < n + k) && decide (g.b < n + k) &&
          IsleDefs.SLP.gatesOk n (k + 1) (gs ++ gs2)) =
        ((decide (g.a < n + k) && decide (g.b < n + k) &&
          IsleDefs.SLP.gatesOk n (k + 1) gs) &&
          IsleDefs.SLP.gatesOk n (k + (g :: gs).length) gs2)
      rw [ih, hlen]
      exact (Bool.and_assoc _ _ _).symm

theorem h0000000000e (ds outs : List Nat) (init : Nat) :
    init ≤ outs.foldl (fun m o => max m (ds.getD o 0)) init ∧
      ∀ o ∈ outs,
        ds.getD o 0 ≤ outs.foldl (fun m o => max m (ds.getD o 0)) init := by
  induction outs generalizing init with
  | nil => simp
  | cons a outs ih =>
      simp only [List.foldl_cons, List.mem_cons]
      constructor
      · exact le_trans (le_max_left init _) (ih (init := max init _)).1
      · intro o ho
        rcases ho with rfl | h
        · exact le_trans (le_max_right init _) (ih (init := max init _)).1
        · exact (ih (init := max init _)).2 o h

theorem h0000000000f (ds outs : List Nat) (init bound : Nat)
    (hinit : init ≤ bound)
    (h : ∀ o ∈ outs, ds.getD o 0 ≤ bound) :
    outs.foldl (fun m o => max m (ds.getD o 0)) init ≤ bound := by
  induction outs generalizing init with
  | nil => simpa using hinit
  | cons a outs ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le hinit (h a (by simp))
      · intro o ho
        exact h o (List.mem_cons_of_mem a ho)

theorem h00000000010 (n : Nat) (c : IsleDefs.SLP) (o : Nat)
    (ho : o ∈ c.outputs) :
    (IsleDefs.SLP.depths n c.gates).getD o 0 ≤ IsleDefs.SLP.depth n c :=
  (h0000000000e _ c.outputs 0).2 o ho

theorem h00000000011 (f : Nat → Nat) (n m N : Nat) :
    ∀ (gs : List IsleDefs.Gate) (k : Nat),
      IsleDefs.SLP.gatesOk N k gs = true →
      (∀ t w, w < N + t → f w < n + m + t) →
      IsleDefs.SLP.gatesOk n (m + k)
        (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate))) =
        true := by
  intro gs
  induction gs with
  | nil => intro k hg hf; rfl
  | cons g gs ih =>
      intro k hg hf
      have hg' : (g.a < N + k ∧ g.b < N + k) ∧
          IsleDefs.SLP.gatesOk N (k + 1) gs = true := by
        have h : (decide (g.a < N + k) && decide (g.b < N + k) &&
            IsleDefs.SLP.gatesOk N (k + 1) gs) = true := hg
        exact ⟨⟨of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).1,
          of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).2⟩,
          (h00000000015 _ _ h).2⟩
      have htail := ih (k + 1) hg'.2 hf
      have hshift : m + (k + 1) = m + k + 1 := by omega
      rw [hshift] at htail
      show (decide (f g.a < n + (m + k)) &&
          decide (f g.b < n + (m + k)) &&
          IsleDefs.SLP.gatesOk n (m + k + 1)
            (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
              IsleDefs.Gate)))) = true
      refine h00000000016 _ _ ⟨h00000000016 _ _ ⟨?_, ?_⟩,
        htail⟩
      · rw [decide_eq_true_eq]
        have h := hf k g.a hg'.1.1
        omega
      · rw [decide_eq_true_eq]
        have h := hf k g.b hg'.1.2
        omega

theorem h00000000014 (ins : List Nat) (full : Nat)
    (gs : List IsleDefs.Gate) (g : IsleDefs.Gate) :
    IsleDefs.SLP.wires ins full (g :: gs) =
      IsleDefs.SLP.wires
        (ins ++ [match g.op with
          | IsleDefs.GateOp.xor =>
              ins.getD g.a 0 ^^^ ins.getD g.b 0
          | IsleDefs.GateOp.xnor =>
              (ins.getD g.a 0 ^^^ ins.getD g.b 0) ^^^ full
          | IsleDefs.GateOp.and =>
              ins.getD g.a 0 &&& ins.getD g.b 0]) full gs := by
  obtain ⟨op, a, b⟩ := g
  cases op with
  | xor => rfl
  | xnor => rfl
  | and => rfl

theorem h00000000012 (f : Nat → Nat) (N M : Nat) (full : Nat)
    (hfnew : ∀ t, f (N + t) = M + t)
    (hfbound : ∀ t w, w < N + t → f w < M + t) :
    ∀ (gs : List IsleDefs.Gate) (W V : List Nat) (k : Nat),
      W.length = M + k → V.length = N + k →
      (∀ w, w < N + k → W.getD (f w) 0 = V.getD w 0) →
      IsleDefs.SLP.gatesOk N k gs = true →
      ∀ w, w < N + k + gs.length →
        (IsleDefs.SLP.wires W full
          (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
            IsleDefs.Gate)))).getD (f w) 0 =
        (IsleDefs.SLP.wires V full gs).getD w 0 := by
  intro gs
  induction gs with
  | nil =>
      intro W V k hW hV hrel hg w hw
      exact hrel w (by simpa using hw)
  | cons g gs ih =>
      intro W V k hW hV hrel hg w hw
      have hg' : (g.a < N + k ∧ g.b < N + k) ∧
          IsleDefs.SLP.gatesOk N (k + 1) gs = true := by
        have h : (decide (g.a < N + k) && decide (g.b < N + k) &&
            IsleDefs.SLP.gatesOk N (k + 1) gs) = true := hg
        exact ⟨⟨of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).1,
          of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).2⟩,
          (h00000000015 _ _ h).2⟩
      have hmask : (match g.op with
            | IsleDefs.GateOp.xor =>
                W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0
            | IsleDefs.GateOp.xnor =>
                (W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0) ^^^ full
            | IsleDefs.GateOp.and =>
                W.getD (f g.a) 0 &&& W.getD (f g.b) 0) =
          (match g.op with
            | IsleDefs.GateOp.xor =>
                V.getD g.a 0 ^^^ V.getD g.b 0
            | IsleDefs.GateOp.xnor =>
                (V.getD g.a 0 ^^^ V.getD g.b 0) ^^^ full
            | IsleDefs.GateOp.and =>
                V.getD g.a 0 &&& V.getD g.b 0) := by
        rw [hrel g.a hg'.1.1, hrel g.b hg'.1.2]
      have stepW : IsleDefs.SLP.wires W full
            ((g :: gs).map (fun g => (⟨g.op, f g.a, f g.b⟩ :
              IsleDefs.Gate))) =
          IsleDefs.SLP.wires
            (W ++ [match g.op with
              | IsleDefs.GateOp.xor =>
                  W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0
              | IsleDefs.GateOp.xnor =>
                  (W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0) ^^^ full
              | IsleDefs.GateOp.and =>
                  W.getD (f g.a) 0 &&& W.getD (f g.b) 0]) full
            (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
              IsleDefs.Gate))) :=
        by
          show IsleDefs.SLP.wires W full
              ((⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate) ::
                gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
                  IsleDefs.Gate))) =
            IsleDefs.SLP.wires
              (W ++ [match g.op with
                | IsleDefs.GateOp.xor =>
                    W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0
                | IsleDefs.GateOp.xnor =>
                    (W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0) ^^^ full
                | IsleDefs.GateOp.and =>
                    W.getD (f g.a) 0 &&& W.getD (f g.b) 0]) full
              (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
                IsleDefs.Gate)))
          exact h00000000014 W full (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate))) (⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate)
      rw [hmask] at stepW
      have stepV : IsleDefs.SLP.wires V full (g :: gs) =
          IsleDefs.SLP.wires
            (V ++ [match g.op with
              | IsleDefs.GateOp.xor =>
                  V.getD g.a 0 ^^^ V.getD g.b 0
              | IsleDefs.GateOp.xnor =>
                  (V.getD g.a 0 ^^^ V.getD g.b 0) ^^^ full
              | IsleDefs.GateOp.and =>
                  V.getD g.a 0 &&& V.getD g.b 0]) full gs :=
        h00000000014 V full gs g
      rw [stepW, stepV]
      refine ih (W ++ [_]) (V ++ [_]) (k + 1) ?_ ?_ ?_ ?_ w ?_
      · simp [List.length_append, hW]; omega
      · simp [List.length_append, hV]; omega
      · intro u hu
        by_cases hold : u < N + k
        · rw [h00000000000 W _ (f u) 0
              (by rw [hW]; exact hfbound k u hold),
            h00000000000 V _ u 0 (by rw [hV]; exact hold)]
          exact hrel u hold
        · have hu' : u = N + k := by omega
          subst hu'
          rw [hfnew k, ← hW, h00000000001,
            ← hV, h00000000001]
      · exact hg'.2
      · simp only [List.length_cons] at hw
        omega

theorem h00000000013 (f : Nat → Nat) (N M C : Nat)
    (hfnew : ∀ t, f (N + t) = M + t)
    (hfbound : ∀ t w, w < N + t → f w < M + t) :
    ∀ (gs : List IsleDefs.Gate) (D E : List Nat) (k : Nat),
      D.length = M + k → E.length = N + k →
      (∀ w, w < N + k → D.getD (f w) 0 ≤ C + E.getD w 0) →
      IsleDefs.SLP.gatesOk N k gs = true →
      ∀ w, w < N + k + gs.length →
        ((gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
            IsleDefs.Gate))).foldl
          (fun ds g => ds ++ [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
          D).getD (f w) 0 ≤
        C + (gs.foldl
          (fun ds g => ds ++ [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
          E).getD w 0 := by
  intro gs
  induction gs with
  | nil =>
      intro D E k hD hE hrel hg w hw
      exact hrel w (by simpa using hw)
  | cons g gs ih =>
      intro D E k hD hE hrel hg w hw
      have hg' : (g.a < N + k ∧ g.b < N + k) ∧
          IsleDefs.SLP.gatesOk N (k + 1) gs = true := by
        have h : (decide (g.a < N + k) && decide (g.b < N + k) &&
            IsleDefs.SLP.gatesOk N (k + 1) gs) = true := hg
        exact ⟨⟨of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).1,
          of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).2⟩,
          (h00000000015 _ _ h).2⟩
      have hnew : max (D.getD (f g.a) 0) (D.getD (f g.b) 0) + 1 ≤
          C + (max (E.getD g.a 0) (E.getD g.b 0) + 1) := by
        have ha := hrel g.a hg'.1.1
        have hb := hrel g.b hg'.1.2
        omega
      apply ih (D ++ [max (D.getD (f g.a) 0) (D.getD (f g.b) 0) + 1])
        (E ++ [max (E.getD g.a 0) (E.getD g.b 0) + 1]) (k + 1)
      · simp [List.length_append, hD]; omega
      · simp [List.length_append, hE]; omega
      · intro u hu
        by_cases hold : u < N + k
        · rw [h00000000000 D _ (f u) 0
              (by rw [hD]; exact hfbound k u hold),
            h00000000000 E _ u 0 (by rw [hE]; exact hold)]
          exact hrel u hold
        · have hu' : u = N + k := by omega
          subst hu'
          rw [hfnew k, ← hD, h00000000001,
            ← hE, h00000000001]
          exact hnew
      · exact hg'.2
      · simp only [List.length_cons] at hw
        omega

theorem h00000000017 (p : IsleDefs.Gate → Bool)
    (xs ys : List IsleDefs.Gate) :
    (xs ++ ys).countP p = xs.countP p + ys.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hx : p x <;> simp [hx, ih] <;> omega

theorem h00000000018 (f : Nat → Nat) (gs : List IsleDefs.Gate) :
    (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
      IsleDefs.Gate))).countP
        (fun g => g.op == IsleDefs.GateOp.and) =
      gs.countP (fun g => g.op == IsleDefs.GateOp.and) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      cases hg : (g.op == IsleDefs.GateOp.and) <;> simp [hg, ih]

theorem main : Isle.Stmt.L_a28cf457c787 → Isle.Stmt.L_f8dcca600cb5 →
    Isle.Stmt.L_0b7dbc13d4d5 := by
  intro h1 h2
  obtain ⟨c1, hw1, houts1, hsize1, hdepth1⟩ := h1
  obtain ⟨c2, hw2, houts2, hsize2, hdepth2⟩ := h2
  set F : List Nat := [0xffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffffffff0000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x6666666666666666666666666666666666666666666666666666666666666666, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000, 0xff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00, 0xff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00, 0x3333333333333333cccccccccccccccc3333333333333333cccccccccccccccc, 0xff0f00f0ff0f00f0ff0f00f0ff0f00ff00f0ff0f00f0ff0f00f0ff0f00f0ff0, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000, 0xcc33cc33cc33cc33cc33cc33cc33cc3333cc33cc33cc33cc33cc33cc33cc33cc, 0xff0f00f0ff0f00ff00f0ff0f00f0ff00ff0f00f0ff0f00ff00f0ff0f00f0ff0, 0xff00ff0f00ff00f0ff00ff0f00ff00ff00ff00f0ff00ff0f00ff00f0ff00ff0, 0xff000000000f00f00000ff0f00f00000000f00f0ff00000f00f000000000ff0, 0xaaaaaaaaaaaaaaaa55555555555555555555555555555555aaaaaaaaaaaaaaaa, 0x2222222222222222111111111111111111111111111111112222222222222222, 0x3f0cf3c0c00c0cc030fc03cf300303300cc0c00c0c3fc0f303303003fc30cf03, 0xa8028010c0139682801c01082104e2531241c004088201e5d144a5016418084, 0x36630aa0a00a6336055039939339500550059339399305506336a00a0aa03663, 0x35b0db020002f95824fd00df4220422632282cc070b723ed6dd4495cea4d4f44, 0x1060a6388020004c14c0800848088453000220081ac24001170300000080e1, 0x3f30f3030c03c0300cfcc0cfc0300c03030c30c0303f03f330c0030cfc0ccfc0, 0x400005451905861741004a08cd2208920165402e412e840040904a90901005c, 0xd23dbd7be55d0dd2a2fa219e16a9e66a4211e33e16fbd351d33a21222222ad33, 0xe8028555d9161095c11c4b00ec26eac11324802a49ac85e591d4ef91f4080d8, 0x12ce30041aa6a6884dd1d08209450aa491200804011bc05c29154a5600cc8cc1, 0xf6bce7baab7e249c9a6fcb0f74aebb7cdff88aef1a69171dabfefb71287297b3, 0x142c26108b7624801860c10e7486395c9958808710691100219c322108229691, 0xe072d7eae048da75a3ae1f2df13991516eced6e9ff603f0186e2b58e21bf1b2e, 0xe07200000000da7500001f2df13900006ece000000003f010000b58e21bf0000, 0x16de50f673b6dee975d514a28ddf22a9e2365e26ed13ea5c2c0b4dff09cd0c7c, 0x6d000f003b00ee005d004a00dd002a002300e200d100a500c000df009c00c70] with hFdef
  have hFlen : F.length = 31 := rfl
  have hinslen : (IsleDefs.inputTables 8).length = 8 := by
    show ((List.range 8).map (fun i =>
      IsleDefs.truthTable 8 (fun x => x.testBit i))).length = 8
    simp
  have hc1len : c1.outputs.length = 31 := by
    have h : (c1.outputs.map (fun o =>
        (IsleDefs.SLP.wires (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
          c1.gates).getD o 0)).length = F.length :=
      congrArg List.length houts1
    rw [List.length_map, hFlen] at h
    exact h
  have hc2len : c2.outputs.length = 8 := by
    have h : (c2.outputs.map (fun o =>
        (IsleDefs.SLP.wires
          ((IsleDefs.inputTables 8) ++ F) (2 ^ (2 ^ 8) - 1)
          c2.gates).getD o 0)).length =
        ((List.range 8).map (fun j => IsleDefs.truthTable 8 (fun x => (IsleDefs.AES.sbox x).testBit j))).length :=
      congrArg List.length houts2
    rw [List.length_map] at h
    simpa using h
  have hw1' : IsleDefs.SLP.gatesOk 8 0 c1.gates = true ∧
      c1.outputs.all
        (fun o => decide (o < 8 + c1.gates.length)) = true :=
    h00000000015 _ _ hw1
  have hw2' : IsleDefs.SLP.gatesOk 39 0 c2.gates = true ∧
      c2.outputs.all
        (fun o => decide (o < 39 + c2.gates.length)) = true :=
    h00000000015 _ _ hw2
  have hsize1' : c1.gates.length ≤ 92 := hsize1
  have hsize2' : c2.gates.length ≤ 102 := hsize2
  set f : Nat → Nat := fun w =>
    if w < 8 then w
    else if w < 39 then c1.outputs.getD (w - 8) 0
    else 8 + c1.gates.length + (w - 39) with hfdef
  have hfnew : ∀ t, f (39 + t) = 8 + c1.gates.length + t := by
    intro t
    rw [hfdef]
    show (if 39 + t < 8 then 39 + t
      else if 39 + t < 39 then c1.outputs.getD (39 + t - 8) 0
      else 8 + c1.gates.length + (39 + t - 39)) =
      8 + c1.gates.length + t
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  have hfbound : ∀ t w, w < 39 + t →
      f w < 8 + c1.gates.length + t := by
    intro t w hw
    by_cases h8 : w < 8
    · have hfw : f w = w := by rw [hfdef]; simp [h8]
      omega
    by_cases h41 : w < 39
    · have hfw : f w = c1.outputs.getD (w - 8) 0 := by
        rw [hfdef]; simp [h8, h41]
      have hmem : c1.outputs.getD (w - 8) 0 ∈ c1.outputs :=
        h00000000004 c1.outputs (w - 8) 0 (by rw [hc1len]; omega)
      have hb := List.all_eq_true.mp hw1'.2 _ hmem
      rw [decide_eq_true_eq] at hb
      omega
    · have hfw : f w = 8 + c1.gates.length + (w - 39) := by
        rw [hfdef]; simp [h8, h41]
      omega
  have hrelW : ∀ w, w < 39 + 0 →
      (IsleDefs.SLP.wires (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
        c1.gates).getD (f w) 0 =
      ((IsleDefs.inputTables 8) ++ F).getD w 0 := by
    intro w hw
    by_cases h8 : w < 8
    · have hfw : f w = w := by rw [hfdef]; simp [h8]
      rw [hfw,
        h00000000009 _ (2 ^ (2 ^ 8) - 1) c1.gates w
          (by rw [hinslen]; omega),
        h00000000000 _ F w 0 (by rw [hinslen]; omega)]
    · have h41 : w < 39 := by omega
      have hfw : f w = c1.outputs.getD (w - 8) 0 := by
        rw [hfdef]; simp [h8, h41]
      have hj : w - 8 < c1.outputs.length := by
        rw [hc1len]; omega
      have hout : (IsleDefs.SLP.wires
            (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
            c1.gates).getD (f w) 0 = F.getD (w - 8) 0 := by
        have h : (c1.outputs.map (fun o =>
            (IsleDefs.SLP.wires
              (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
              c1.gates).getD o 0)).getD (w - 8) 0 =
            F.getD (w - 8) 0 :=
          congrArg (fun l : List Nat => l.getD (w - 8) 0) houts1
        rw [hfw]
        exact (h00000000003 c1.outputs
          (fun o => (IsleDefs.SLP.wires
            (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
            c1.gates).getD o 0) (w - 8) 0 0 hj).symm.trans h
      rw [hout]
      have hw' : w =
          (IsleDefs.inputTables 8).length + (w - 8) := by
        rw [hinslen]; omega
      conv_rhs => rw [hw']
      exact (h00000000002 _ F (w - 8) 0).symm
  have hrelD : ∀ w, w < 39 + 0 →
      (IsleDefs.SLP.depths 8 c1.gates).getD (f w) 0 ≤
        25 + (List.replicate 39 0).getD w 0 := by
    intro w hw
    by_cases h8 : w < 8
    · have hfw : f w = w := by rw [hfdef]; simp [h8]
      rw [hfw, h0000000000c 8 c1.gates w h8,
        h00000000005 39 w 0 0 (by omega)]
      omega
    · have h39 : w < 39 := by omega
      have hfw : f w = c1.outputs.getD (w - 8) 0 := by
        rw [hfdef]; simp [h8, h39]
      have hmem : c1.outputs.getD (w - 8) 0 ∈ c1.outputs :=
        h00000000004 c1.outputs (w - 8) 0 (by rw [hc1len]; omega)
      have hle := le_trans (h00000000010 8 c1 _ hmem) hdepth1
      rw [hfw, h00000000005 39 w 0 0 (by omega)]
      exact hle
  have hwires := h00000000012 f 39 (8 + c1.gates.length) (2 ^ (2 ^ 8) - 1)
    hfnew hfbound c2.gates
    (IsleDefs.SLP.wires (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
      c1.gates)
    ((IsleDefs.inputTables 8) ++ F) 0
    (by simp [h00000000008, hinslen])
    (by simp [List.length_append, hFlen, hinslen])
    hrelW hw2'.1
  have hdepths := h00000000013 f 39 (8 + c1.gates.length) 25 hfnew
    hfbound c2.gates (IsleDefs.SLP.depths 8 c1.gates)
    (List.replicate 39 0) 0
    (by simp [h0000000000b]) (by simp) hrelD hw2'.1
  set G : List IsleDefs.Gate := c1.gates ++
    c2.gates.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
      IsleDefs.Gate)) with hGdef
  set O : List Nat := c2.outputs.map f with hOdef
  have hgatesG : IsleDefs.SLP.gatesOk 8 0 G = true := by
    have htail := h00000000011 f 8 c1.gates.length 39 c2.gates 0
      hw2'.1 hfbound
    rw [hGdef, h0000000000d, zero_add]
    exact h00000000016 _ _ ⟨hw1'.1, htail⟩
  have hc2bound : ∀ o ∈ c2.outputs, o < 39 + c2.gates.length := by
    intro o ho
    have h := List.all_eq_true.mp hw2'.2 o ho
    exact of_decide_eq_true h
  have hwell : IsleDefs.SLP.wellFormed 8
      (⟨G, O⟩ : IsleDefs.SLP) = true := by
    show (IsleDefs.SLP.gatesOk 8 0 G &&
      O.all (fun o => decide (o < 8 + G.length))) = true
    refine h00000000016 _ _ ⟨hgatesG, ?_⟩
    apply List.all_eq_true.mpr
    intro o ho
    rw [hOdef] at ho
    obtain ⟨o2, ho2, rfl⟩ := List.mem_map.mp ho
    have hb := hfbound c2.gates.length o2 (hc2bound o2 ho2)
    show decide (f o2 < 8 + G.length) = true
    rw [decide_eq_true_eq, hGdef, List.length_append,
      List.length_map]
    omega
  have hlenO : O.length = 8 := by
    rw [hOdef, List.length_map]
    exact hc2len
  have houtsG : IsleDefs.SLP.outs
        (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
        (⟨G, O⟩ : IsleDefs.SLP) =
      (List.range 8).map (fun j => IsleDefs.truthTable 8 (fun x => (IsleDefs.AES.sbox x).testBit j)) := by
    have hmap : O.map (fun o =>
          (IsleDefs.SLP.wires (IsleDefs.inputTables 8)
            (2 ^ (2 ^ 8) - 1) G).getD o 0) =
        c2.outputs.map (fun o =>
          (IsleDefs.SLP.wires
            ((IsleDefs.inputTables 8) ++ F) (2 ^ (2 ^ 8) - 1)
            c2.gates).getD o 0) := by
      rw [hOdef, List.map_map]
      apply List.map_congr_left
      intro o ho
      have h := hwires o (by
        have hb := hc2bound o ho
        omega)
      rw [hGdef, h0000000000a]
      exact h
    show O.map (fun o =>
        (IsleDefs.SLP.wires (IsleDefs.inputTables 8)
          (2 ^ (2 ^ 8) - 1) G).getD o 0) =
      (List.range 8).map (fun j => IsleDefs.truthTable 8 (fun x => (IsleDefs.AES.sbox x).testBit j))
    rw [hmap]
    exact houts2
  have hdepthG : IsleDefs.SLP.depth 8 (⟨G, O⟩ : IsleDefs.SLP) ≤
      50 := by
    show O.foldl (fun m o =>
      max m ((IsleDefs.SLP.depths 8 G).getD o 0)) 0 ≤ 50
    apply h0000000000f _ O 0 50 (by omega)
    intro o ho
    rw [hOdef] at ho
    obtain ⟨o2, ho2, rfl⟩ := List.mem_map.mp ho
    have h := hdepths o2 (by
      have hb := hc2bound o2 ho2
      omega)
    have h2 : (IsleDefs.SLP.depths 39 c2.gates).getD o2 0 ≤ 14 :=
      le_trans (h00000000010 39 c2 o2 ho2) hdepth2
    have hconv : IsleDefs.SLP.depths 8 G =
        (c2.gates.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
          IsleDefs.Gate))).foldl
          (fun ds g => ds ++
            [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
          (IsleDefs.SLP.depths 8 c1.gates) := by
      rw [hGdef]
      exact List.foldl_append
    rw [hconv]
    have h2' : (c2.gates.foldl
        (fun ds g => ds ++
          [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
        (List.replicate 39 0)).getD o2 0 ≤ 14 := h2
    omega
  have hsizeG : (⟨G, O⟩ : IsleDefs.SLP).size ≤ 200 := by
    show G.length ≤ 200
    rw [hGdef, List.length_append, List.length_map]
    omega
  show ∃ c : IsleDefs.SLP,
    IsleDefs.SLP.computes 8 8 IsleDefs.AES.sbox c = true ∧
      c.size ≤ 200 ∧ IsleDefs.SLP.depth 8 c ≤ 50
  refine ⟨⟨G, O⟩, ?_, hsizeG, hdepthG⟩
  show (IsleDefs.SLP.wellFormed 8 (⟨G, O⟩ : IsleDefs.SLP) &&
      O.length == 8 &&
      IsleDefs.SLP.outs (IsleDefs.inputTables 8) (2 ^ (2 ^ 8) - 1)
        (⟨G, O⟩ : IsleDefs.SLP) ==
        (List.range 8).map (fun j => IsleDefs.truthTable 8 (fun x => (IsleDefs.AES.sbox x).testBit j))) = true
  exact h00000000016 _ _
    ⟨h00000000016 _ _ ⟨hwell, beq_iff_eq.mpr hlenO⟩,
      beq_iff_eq.mpr houtsG⟩
