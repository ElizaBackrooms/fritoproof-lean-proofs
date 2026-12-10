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
    (gs : List IsleDefs.Gate) (g : IsleDefs.Gate)
    (hg : g.op = IsleDefs.GateOp.xor) :
    IsleDefs.SLP.wires ins full (g :: gs) =
      IsleDefs.SLP.wires
        (ins ++ [ins.getD g.a 0 ^^^ ins.getD g.b 0]) full gs := by
  obtain ⟨op, a, b⟩ := g
  cases op with
  | xor => rfl
  | xnor => cases hg
  | and => cases hg

theorem h00000000012 (f : Nat → Nat) (N M : Nat)
    (hfnew : ∀ t, f (N + t) = M + t)
    (hfbound : ∀ t w, w < N + t → f w < M + t) :
    ∀ (gs : List IsleDefs.Gate) (W V : List Nat) (k : Nat),
      W.length = M + k → V.length = N + k →
      (∀ w, w < N + k → W.getD (f w) 0 = V.getD w 0) →
      IsleDefs.SLP.gatesOk N k gs = true →
      gs.all (fun g => g.op == IsleDefs.GateOp.xor) = true →
      ∀ w, w < N + k + gs.length →
        (IsleDefs.SLP.wires W 0
          (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
            IsleDefs.Gate)))).getD (f w) 0 =
        (IsleDefs.SLP.wires V 0 gs).getD w 0 := by
  intro gs
  induction gs with
  | nil =>
      intro W V k hW hV hrel hg hx w hw
      exact hrel w (by simpa using hw)
  | cons g gs ih =>
      intro W V k hW hV hrel hg hx w hw
      have hg' : (g.a < N + k ∧ g.b < N + k) ∧
          IsleDefs.SLP.gatesOk N (k + 1) gs = true := by
        have h : (decide (g.a < N + k) && decide (g.b < N + k) &&
            IsleDefs.SLP.gatesOk N (k + 1) gs) = true := hg
        exact ⟨⟨of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).1,
          of_decide_eq_true (h00000000015 _ _
            (h00000000015 _ _ h).1).2⟩,
          (h00000000015 _ _ h).2⟩
      have hx' : g.op = IsleDefs.GateOp.xor ∧
          gs.all (fun g => g.op == IsleDefs.GateOp.xor) = true := by
        have h : ((g.op == IsleDefs.GateOp.xor) &&
            gs.all (fun g => g.op == IsleDefs.GateOp.xor)) =
            true := hx
        exact ⟨beq_iff_eq.mp (h00000000015 _ _ h).1,
          (h00000000015 _ _ h).2⟩
      have hmask : W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0 =
          V.getD g.a 0 ^^^ V.getD g.b 0 := by
        rw [hrel g.a hg'.1.1, hrel g.b hg'.1.2]
      have stepW : IsleDefs.SLP.wires W 0
            ((g :: gs).map (fun g => (⟨g.op, f g.a, f g.b⟩ :
              IsleDefs.Gate))) =
          IsleDefs.SLP.wires
            (W ++ [W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0]) 0
            (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
              IsleDefs.Gate))) :=
        by
          show IsleDefs.SLP.wires W 0
              ((⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate) ::
                gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
                  IsleDefs.Gate))) =
            IsleDefs.SLP.wires
              (W ++ [W.getD (f g.a) 0 ^^^ W.getD (f g.b) 0]) 0
              (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
                IsleDefs.Gate)))
          exact h00000000014 W 0 (gs.map (fun g => (⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate))) (⟨g.op, f g.a, f g.b⟩ : IsleDefs.Gate) hx'.1
      rw [hmask] at stepW
      have stepV : IsleDefs.SLP.wires V 0 (g :: gs) =
          IsleDefs.SLP.wires
            (V ++ [V.getD g.a 0 ^^^ V.getD g.b 0]) 0 gs :=
        h00000000014 V 0 gs g hx'.1
      rw [stepW, stepV]
      apply ih (W ++ [V.getD g.a 0 ^^^ V.getD g.b 0])
        (V ++ [V.getD g.a 0 ^^^ V.getD g.b 0]) (k + 1)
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
      · exact hx'.2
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

theorem main : Isle.Stmt.L_212f6fd3f591 → Isle.Stmt.L_80c66d83235a →
    Isle.Stmt.L_2b2e1b9e3ea0 := by
  intro h1 h2
  obtain ⟨c1, hw1, hx1, houts1, hsize1, hdepth1⟩ := h1
  obtain ⟨c2, hw2, hx2, houts2, hsize2, hdepth2⟩ := h2
  set F : List Nat := [67371008, 33619968, 16448, 1075838976, 268959744, 33554434, 2105344, 2151677952, 257, 65792, 2155872256, 2147483776, 32896, 269484032, 8224, 270532608, 8421376, 2056, 526336, 263168, 4210688, 67108868, 1028, 4112, 514, 2147500096, 33816578, 33685506, 538976256, 16777473, 2147483777, 2147483784, 269516928, 1073774720, 134250624, 16810112, 33153, 269484048, 806354944, 270532624, 12320, 134219784, 8947712, 67372032, 8487168, 2189492224, 134221840, 1077952512, 2223243264, 67239940, 536887360, 2424832000, 16777730, 2151694464, 527364, 67635204] with hFdef
  have hFlen : F.length = 56 := rfl
  have hc1len : c1.outputs.length = 56 := by
    have h : (c1.outputs.map (fun o =>
        (IsleDefs.SLP.wires ((List.range 32).map (fun i => 2 ^ i)) 0
          c1.gates).getD o 0)).length = F.length :=
      congrArg List.length houts1
    rw [List.length_map, hFlen] at h
    exact h
  have hc2len : c2.outputs.length = 32 := by
    have h : (c2.outputs.map (fun o =>
        (IsleDefs.SLP.wires
          (((List.range 32).map (fun i => 2 ^ i)) ++ F) 0
          c2.gates).getD o 0)).length =
        (IsleDefs.linearRows 32 IsleDefs.AES.mixColumns).length :=
      congrArg List.length houts2
    have hrows : (IsleDefs.linearRows 32
        IsleDefs.AES.mixColumns).length = 32 := by
      show ((List.range 32).map (fun j =>
        (List.range 32).foldl (fun r i =>
          if (IsleDefs.AES.mixColumns (2 ^ i)).testBit j
          then r ||| (1 <<< i) else r) 0)).length = 32
      rw [List.length_map, List.length_range]
    rw [List.length_map, hrows] at h
    exact h
  have hw1' : IsleDefs.SLP.gatesOk 32 0 c1.gates = true ∧
      c1.outputs.all
        (fun o => decide (o < 32 + c1.gates.length)) = true :=
    h00000000015 _ _ hw1
  have hw2' : IsleDefs.SLP.gatesOk 88 0 c2.gates = true ∧
      c2.outputs.all
        (fun o => decide (o < 88 + c2.gates.length)) = true :=
    h00000000015 _ _ hw2
  have hx1' : c1.gates.all
      (fun g => g.op == IsleDefs.GateOp.xor) = true := hx1
  have hx2' : c2.gates.all
      (fun g => g.op == IsleDefs.GateOp.xor) = true := hx2
  have hsize1' : c1.gates.length ≤ 56 := hsize1
  have hsize2' : c2.gates.length ≤ 43 := hsize2
  set f : Nat → Nat := fun w =>
    if w < 32 then w
    else if w < 88 then c1.outputs.getD (w - 32) 0
    else 32 + c1.gates.length + (w - 88) with hfdef
  have hfnew : ∀ t, f (88 + t) = 32 + c1.gates.length + t := by
    intro t
    rw [hfdef]
    show (if 88 + t < 32 then 88 + t
      else if 88 + t < 88 then c1.outputs.getD (88 + t - 32) 0
      else 32 + c1.gates.length + (88 + t - 88)) =
      32 + c1.gates.length + t
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  have hfbound : ∀ t w, w < 88 + t →
      f w < 32 + c1.gates.length + t := by
    intro t w hw
    by_cases h32 : w < 32
    · have hfw : f w = w := by rw [hfdef]; simp [h32]
      omega
    by_cases h61 : w < 88
    · have hfw : f w = c1.outputs.getD (w - 32) 0 := by
        rw [hfdef]; simp [h32, h61]
      have hmem : c1.outputs.getD (w - 32) 0 ∈ c1.outputs :=
        h00000000004 c1.outputs (w - 32) 0 (by rw [hc1len]; omega)
      have hb := List.all_eq_true.mp hw1'.2 _ hmem
      rw [decide_eq_true_eq] at hb
      omega
    · have hfw : f w = 32 + c1.gates.length + (w - 88) := by
        rw [hfdef]; simp [h32, h61]
      omega
  have hrelW : ∀ w, w < 88 + 0 →
      (IsleDefs.SLP.wires ((List.range 32).map (fun i => 2 ^ i)) 0
        c1.gates).getD (f w) 0 =
      (((List.range 32).map (fun i => 2 ^ i)) ++ F).getD w 0 := by
    intro w hw
    by_cases h32 : w < 32
    · have hfw : f w = w := by rw [hfdef]; simp [h32]
      rw [hfw,
        h00000000009 _ 0 c1.gates w (by simp [h32]),
        h00000000000 _ F w 0 (by simp [h32])]
    · have h61 : w < 88 := by omega
      have hfw : f w = c1.outputs.getD (w - 32) 0 := by
        rw [hfdef]; simp [h32, h61]
      have hj : w - 32 < c1.outputs.length := by
        rw [hc1len]; omega
      have hout : (IsleDefs.SLP.wires
            ((List.range 32).map (fun i => 2 ^ i)) 0
            c1.gates).getD (f w) 0 = F.getD (w - 32) 0 := by
        have h : (c1.outputs.map (fun o =>
            (IsleDefs.SLP.wires
              ((List.range 32).map (fun i => 2 ^ i)) 0
              c1.gates).getD o 0)).getD (w - 32) 0 =
            F.getD (w - 32) 0 :=
          congrArg (fun l : List Nat => l.getD (w - 32) 0) houts1
        rw [hfw]
        exact (h00000000003 c1.outputs
          (fun o => (IsleDefs.SLP.wires
            ((List.range 32).map (fun i => 2 ^ i)) 0
            c1.gates).getD o 0) (w - 32) 0 0 hj).symm.trans h
      rw [hout]
      have hw' : w =
          ((List.range 32).map (fun i => 2 ^ i)).length + (w - 32) := by
        simp; omega
      conv_rhs => rw [hw']
      exact (h00000000002 _ F (w - 32) 0).symm
  have hrelD : ∀ w, w < 88 + 0 →
      (IsleDefs.SLP.depths 32 c1.gates).getD (f w) 0 ≤
        2 + (List.replicate 88 0).getD w 0 := by
    intro w hw
    by_cases h32 : w < 32
    · have hfw : f w = w := by rw [hfdef]; simp [h32]
      rw [hfw, h0000000000c 32 c1.gates w h32,
        h00000000005 88 w 0 0 (by omega)]
      omega
    · have h61 : w < 88 := by omega
      have hfw : f w = c1.outputs.getD (w - 32) 0 := by
        rw [hfdef]; simp [h32, h61]
      have hmem : c1.outputs.getD (w - 32) 0 ∈ c1.outputs :=
        h00000000004 c1.outputs (w - 32) 0 (by rw [hc1len]; omega)
      have hle := le_trans (h00000000010 32 c1 _ hmem) hdepth1
      rw [hfw, h00000000005 88 w 0 0 (by omega)]
      exact hle
  have hwires := h00000000012 f 88 (32 + c1.gates.length) hfnew
    hfbound c2.gates
    (IsleDefs.SLP.wires ((List.range 32).map (fun i => 2 ^ i)) 0
      c1.gates)
    (((List.range 32).map (fun i => 2 ^ i)) ++ F) 0
    (by simp [h00000000008])
    (by simp [List.length_append, hFlen])
    hrelW hw2'.1 hx2'
  have hdepths := h00000000013 f 88 (32 + c1.gates.length) 2 hfnew
    hfbound c2.gates (IsleDefs.SLP.depths 32 c1.gates)
    (List.replicate 88 0) 0
    (by simp [h0000000000b]) (by simp) hrelD hw2'.1
  set G : List IsleDefs.Gate := c1.gates ++
    c2.gates.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
      IsleDefs.Gate)) with hGdef
  set O : List Nat := c2.outputs.map f with hOdef
  have hgatesG : IsleDefs.SLP.gatesOk 32 0 G = true := by
    have htail := h00000000011 f 32 c1.gates.length 88 c2.gates 0
      hw2'.1 hfbound
    rw [hGdef, h0000000000d, zero_add]
    exact h00000000016 _ _ ⟨hw1'.1, htail⟩
  have hc2bound : ∀ o ∈ c2.outputs, o < 88 + c2.gates.length := by
    intro o ho
    have h := List.all_eq_true.mp hw2'.2 o ho
    exact of_decide_eq_true h
  have hwell : IsleDefs.SLP.wellFormed 32
      (⟨G, O⟩ : IsleDefs.SLP) = true := by
    show (IsleDefs.SLP.gatesOk 32 0 G &&
      O.all (fun o => decide (o < 32 + G.length))) = true
    refine h00000000016 _ _ ⟨hgatesG, ?_⟩
    apply List.all_eq_true.mpr
    intro o ho
    rw [hOdef] at ho
    obtain ⟨o2, ho2, rfl⟩ := List.mem_map.mp ho
    have hb := hfbound c2.gates.length o2 (hc2bound o2 ho2)
    show decide (f o2 < 32 + G.length) = true
    rw [decide_eq_true_eq, hGdef, List.length_append,
      List.length_map]
    omega
  have hxorG : IsleDefs.SLP.xorOnly (⟨G, O⟩ : IsleDefs.SLP) =
      true := by
    show G.all (fun g => g.op == IsleDefs.GateOp.xor) = true
    rw [hGdef, List.all_append, List.all_map]
    refine h00000000016 _ _ ⟨hx1', ?_⟩
    apply List.all_eq_true.mpr
    intro g hg
    exact List.all_eq_true.mp hx2' g hg
  have hlenO : O.length = 32 := by
    rw [hOdef, List.length_map]
    exact hc2len
  have houtsG : IsleDefs.SLP.outs
        ((List.range 32).map (fun i => 2 ^ i)) 0
        (⟨G, O⟩ : IsleDefs.SLP) =
      IsleDefs.linearRows 32 IsleDefs.AES.mixColumns := by
    have hmap : O.map (fun o =>
          (IsleDefs.SLP.wires ((List.range 32).map (fun i => 2 ^ i))
            0 G).getD o 0) =
        c2.outputs.map (fun o =>
          (IsleDefs.SLP.wires
            (((List.range 32).map (fun i => 2 ^ i)) ++ F) 0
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
        (IsleDefs.SLP.wires ((List.range 32).map (fun i => 2 ^ i))
          0 G).getD o 0) =
      IsleDefs.linearRows 32 IsleDefs.AES.mixColumns
    rw [hmap]
    exact houts2
  have hdepthG : IsleDefs.SLP.depth 32 (⟨G, O⟩ : IsleDefs.SLP) ≤
      4 := by
    show O.foldl (fun m o =>
      max m ((IsleDefs.SLP.depths 32 G).getD o 0)) 0 ≤ 4
    apply h0000000000f _ O 0 4 (by omega)
    intro o ho
    rw [hOdef] at ho
    obtain ⟨o2, ho2, rfl⟩ := List.mem_map.mp ho
    have h := hdepths o2 (by
      have hb := hc2bound o2 ho2
      omega)
    have h2 : (IsleDefs.SLP.depths 88 c2.gates).getD o2 0 ≤ 2 :=
      le_trans (h00000000010 88 c2 o2 ho2) hdepth2
    have hconv : IsleDefs.SLP.depths 32 G =
        (c2.gates.map (fun g => (⟨g.op, f g.a, f g.b⟩ :
          IsleDefs.Gate))).foldl
          (fun ds g => ds ++
            [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
          (IsleDefs.SLP.depths 32 c1.gates) := by
      rw [hGdef]
      exact List.foldl_append
    rw [hconv]
    have h2' : (c2.gates.foldl
        (fun ds g => ds ++
          [max (ds.getD g.a 0) (ds.getD g.b 0) + 1])
        (List.replicate 88 0)).getD o2 0 ≤ 2 := h2
    omega
  have hsizeG : (⟨G, O⟩ : IsleDefs.SLP).size ≤ 99 := by
    show G.length ≤ 99
    rw [hGdef, List.length_append, List.length_map]
    omega
  show ∃ c : IsleDefs.SLP,
    IsleDefs.SLP.computesLinear 32 IsleDefs.AES.mixColumns c = true ∧
      c.size ≤ 99 ∧ IsleDefs.SLP.depth 32 c ≤ 4
  refine ⟨⟨G, O⟩, ?_, hsizeG, hdepthG⟩
  show (IsleDefs.SLP.wellFormed 32 (⟨G, O⟩ : IsleDefs.SLP) &&
      IsleDefs.SLP.xorOnly (⟨G, O⟩ : IsleDefs.SLP) &&
      O.length == 32 &&
      IsleDefs.SLP.outs ((List.range 32).map (fun i => 2 ^ i)) 0
        (⟨G, O⟩ : IsleDefs.SLP) ==
        IsleDefs.linearRows 32 IsleDefs.AES.mixColumns) = true
  exact h00000000016 _ _ ⟨h00000000016 _ _
    ⟨h00000000016 _ _ ⟨hwell, hxorG⟩,
      beq_iff_eq.mpr hlenO⟩, beq_iff_eq.mpr houtsG⟩
