-- proofminer contest5 proof at_f736c4f23a5e on lm_0bc994747114, verified
def cfSelXor (gs : List Nat) (m : Nat) : Nat :=
  (gs.foldr (fun g p => (p.1 + 1, p.2 ^^^ (if m.testBit p.1 then g else 0))) (0, 0)).2

theorem cfSelXor_fst (gs : List Nat) (m k acc : Nat) :
    (gs.foldr (fun g p => (p.1 + 1, p.2 ^^^ (if m.testBit p.1 then g else 0))) (k, acc)).1
      = k + gs.length := by
  induction gs generalizing k acc with
  | nil => simp
  | cons g gs ih => simp only [List.foldr_cons, List.length_cons]; rw [ih]; omega

theorem cfSelXor_nil (m : Nat) : cfSelXor [] m = 0 := rfl

theorem cfSelXor_cons (g : Nat) (gs : List Nat) (m : Nat) :
    cfSelXor (g :: gs) m
      = cfSelXor gs m ^^^ (if m.testBit gs.length then g else 0) := by
  unfold cfSelXor
  simp only [List.foldr_cons]
  rw [cfSelXor_fst gs m 0 0]
  simp

theorem cfSelXor_congr (gs : List Nat) (m m' : Nat)
    (h : ∀ k, k < gs.length → m.testBit k = m'.testBit k) :
    cfSelXor gs m = cfSelXor gs m' := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [cfSelXor_cons, cfSelXor_cons,
      ih (fun k hk => h k (by simp only [List.length_cons]; omega)),
      h gs.length (by simp)]

def cfLane2Step (m n : Nat) (flip : Bool) : Nat :=
  m ||| ((if flip then m ^^^ (2 ^ n - 1) else m) <<< n)

def cfLane2 (j : Nat) (gs : List Nat) (t : Nat) : Nat :=
  (gs.foldr (fun g p => (p.1 + 1, cfLane2Step p.2 (2 ^ p.1) (g.testBit j)))
    (0, if t.testBit j then 1 else 0)).2

theorem cfLane2_fst (j : Nat) (gs : List Nat) (k mask : Nat) :
    (gs.foldr (fun g p => (p.1 + 1, cfLane2Step p.2 (2 ^ p.1) (g.testBit j))) (k, mask)).1
      = k + gs.length := by
  induction gs generalizing k mask with
  | nil => simp
  | cons g gs ih => simp only [List.foldr_cons, List.length_cons]; rw [ih]; omega

theorem cfLane2_nil (j t : Nat) : cfLane2 j [] t = (if t.testBit j then 1 else 0) := rfl

theorem cfLane2_cons (j g : Nat) (gs : List Nat) (t : Nat) :
    cfLane2 j (g :: gs) t = cfLane2Step (cfLane2 j gs t) (2 ^ gs.length) (g.testBit j) := by
  unfold cfLane2
  simp only [List.foldr_cons]
  rw [cfLane2_fst j gs 0 _]
  simp

theorem cfTestBit_pow_true (m len : Nat) (hge : 2 ^ len ≤ m) (hlt : m < 2 ^ (len + 1)) :
    m.testBit len = true := by
  have hdiv : m / 2 ^ len = 1 := by
    apply Nat.div_eq_of_lt_le
    · simp [hge]
    · rw [Nat.pow_succ] at hlt; omega
  have h1 : m.testBit len = (m / 2 ^ len).testBit 0 := by
    rw [← Nat.testBit_add m 0 len]; simp
  rw [h1, hdiv]; decide

theorem cfSelXor_mod (gs : List Nat) (m : Nat) :
    cfSelXor gs m = cfSelXor gs (m % 2 ^ gs.length) :=
  cfSelXor_congr gs m _ (fun k hk => by
    rw [Nat.testBit_mod_two_pow]; simp [hk])

theorem cfLane2_lt (j : Nat) (gs : List Nat) (t : Nat) :
    cfLane2 j gs t < 2 ^ (2 ^ gs.length) := by
  induction gs generalizing t with
  | nil => simp [cfLane2_nil]; split <;> simp
  | cons g gs ih =>
    have hm := ih (t := t)
    have hcomp : (if g.testBit j then cfLane2 j gs t ^^^ (2 ^ (2 ^ gs.length) - 1)
        else cfLane2 j gs t) < 2 ^ (2 ^ gs.length) := by
      split
      · apply Nat.xor_lt_two_pow hm
        have hpos : 0 < 2 ^ (2 ^ gs.length) := Nat.pow_pos (by decide)
        omega
      · exact hm
    have hpow : (2 : Nat) ^ (2 ^ (gs.length + 1)) = 2 ^ (2 ^ gs.length + 2 ^ gs.length) := by
      congr 1; rw [Nat.pow_succ]; omega
    rw [cfLane2_cons]
    show cfLane2Step (cfLane2 j gs t) (2 ^ gs.length) (g.testBit j) < 2 ^ (2 ^ (gs.length + 1))
    unfold cfLane2Step
    rw [hpow]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide)
        (Nat.le_add_right _ _))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le hcomp (Nat.le_refl _) (Nat.pow_pos (by decide))

theorem cfLane2_spec (j : Nat) (gs : List Nat) (t m : Nat) (hm : m < 2 ^ gs.length) :
    (cfLane2 j gs t).testBit m = (t ^^^ cfSelXor gs m).testBit j := by
  induction gs generalizing t m with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    cases h : t.testBit j <;> simp [cfLane2_nil, cfSelXor_nil, h]
  | cons g gs ih =>
    have hlen : m < 2 ^ gs.length + 2 ^ gs.length := by
      have h := hm
      simp only [List.length_cons, Nat.pow_succ] at h
      omega
    rw [cfLane2_cons]
    show (cfLane2Step (cfLane2 j gs t) (2 ^ gs.length) (g.testBit j)).testBit m
        = (t ^^^ cfSelXor (g :: gs) m).testBit j
    unfold cfLane2Step
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt : m < 2 ^ gs.length
    · have hnot : ¬ m ≥ 2 ^ gs.length := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
      rw [ih t m hlt, cfSelXor_cons, Nat.testBit_lt_two_pow hlt]
      simp
    · have hge : m ≥ 2 ^ gs.length := by omega
      have hlt2 : m - 2 ^ gs.length < 2 ^ gs.length := by omega
      have hlow : (cfLane2 j gs t).testBit m = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cfLane2_lt j gs t)
          (Nat.pow_le_pow_right (by decide) hge))
      have hmod : m % 2 ^ gs.length = m - 2 ^ gs.length := by
        calc m % 2 ^ gs.length = (2 ^ gs.length + (m - 2 ^ gs.length)) % 2 ^ gs.length := by
              rw [Nat.add_sub_cancel' hge]
          _ = m - 2 ^ gs.length := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      have hsel : cfSelXor (g :: gs) m = cfSelXor gs (m - 2 ^ gs.length) ^^^ g := by
        rw [cfSelXor_cons, cfTestBit_pow_true m gs.length hge (by
          simp only [List.length_cons] at hm; exact hm)]
        simp only [if_true]
        rw [cfSelXor_mod gs m, hmod]
      have hd : decide (m ≥ 2 ^ gs.length) = true := by simp [hge]
      rw [hd]
      simp only [Bool.true_and, hlow, Bool.false_or]
      by_cases hg : g.testBit j
      · rw [if_pos hg, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
        have hd2 : decide (m - 2 ^ gs.length < 2 ^ gs.length) = true := by
          simp [hlt2]
        rw [hd2, ih t (m - 2 ^ gs.length) hlt2]
        rw [hsel]
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
        cases ht : t.testBit j <;> cases hs : (cfSelXor gs (m - 2 ^ gs.length)).testBit j <;>
          simp [ht, hs, hg]
      · rw [if_neg hg, ih t (m - 2 ^ gs.length) hlt2]
        rw [hsel]
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
        cases ht : t.testBit j <;> cases hs : (cfSelXor gs (m - 2 ^ gs.length)).testBit j <;>
          simp [ht, hs, hg]

def cfAddMask (bs : List Nat) (m : Nat) : List Nat :=
  bs.foldr (fun b f m => (b ^^^ m) :: f (b &&& m)) (fun _ => []) m

theorem cfAddMask_nil (m : Nat) : cfAddMask [] m = [] := rfl

theorem cfAddMask_cons (b : Nat) (bs : List Nat) (m : Nat) :
    cfAddMask (b :: bs) m = (b ^^^ m) :: cfAddMask bs (b &&& m) := rfl

def cfVal (bs : List Nat) (i : Nat) : Nat :=
  bs.foldr (fun b acc => (if b.testBit i then 1 else 0) + 2 * acc) 0

theorem cfVal_nil (i : Nat) : cfVal [] i = 0 := rfl

theorem cfVal_cons (b : Nat) (bs : List Nat) (i : Nat) :
    cfVal (b :: bs) i = (if b.testBit i then 1 else 0) + 2 * cfVal bs i := rfl

theorem cfAddMask_length (bs : List Nat) (m : Nat) : (cfAddMask bs m).length = bs.length := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => simp [cfAddMask_cons, ih]

theorem cfVal_lt (bs : List Nat) (i : Nat) : cfVal bs i < 2 ^ bs.length := by
  induction bs with
  | nil => simp [cfVal_nil]
  | cons b bs ih =>
    simp only [cfVal_cons, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem cfAddMask_val (bs : List Nat) (m i : Nat)
    (h : cfVal bs i + (if m.testBit i then 1 else 0) < 2 ^ bs.length) :
    cfVal (cfAddMask bs m) i = cfVal bs i + (if m.testBit i then 1 else 0) := by
  induction bs generalizing m with
  | nil => cases hm' : m.testBit i <;> simp [cfAddMask_nil, cfVal_nil, hm'] at h ⊢
  | cons b bs ih =>
    simp only [cfAddMask_cons, cfVal_cons, List.length_cons, Nat.pow_succ] at *
    have hb : (if b.testBit i then 1 else 0) ≤ 1 := by split <;> simp
    have hm : (if m.testBit i then 1 else 0) ≤ 1 := by split <;> simp
    have hcarry : cfVal bs i + (if (b &&& m).testBit i then 1 else 0) < 2 ^ bs.length := by
      rw [Nat.testBit_and]
      cases hb' : b.testBit i <;> cases hm' : m.testBit i <;> simp [hb', hm'] at h ⊢ <;> omega
    rw [ih (b &&& m) hcarry, Nat.testBit_xor, Nat.testBit_and]
    cases hb' : b.testBit i <;> cases hm' : m.testBit i <;> simp [hb', hm'] <;> omega

theorem cfFoldl_addMask_val (ms : List Nat) (bs : List Nat) (i : Nat)
    (hbs : bs.length = 9) (h : cfVal bs i + ms.length < 512) :
    cfVal (ms.foldl cfAddMask bs) i = cfVal bs i + (ms.filter (fun m => m.testBit i)).length := by
  induction ms generalizing bs with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons, List.length_cons] at *
    have hlen : (cfAddMask bs m).length = 9 := by rw [cfAddMask_length, hbs]
    have hbit : (if m.testBit i then 1 else 0) ≤ 1 := by split <;> simp
    have hstep : cfVal (cfAddMask bs m) i = cfVal bs i + (if m.testBit i then 1 else 0) :=
      cfAddMask_val bs m i (by rw [hbs]; omega)
    have hnext : cfVal (cfAddMask bs m) i + ms.length < 512 := by rw [hstep]; omega
    rw [ih (cfAddMask bs m) hlen hnext, hstep]
    by_cases hm : m.testBit i
    · simp [hm]; omega
    · simp [hm]

def cfCheckCert (gens : List Nat) (t : Nat) : Bool :=
  let bs := (List.range 256).foldl (fun bs j => cfAddMask bs (cfLane2 j gens t)) (List.replicate 9 0)
  (bs.getD 8 0 ||| bs.getD 7 0 ||| (bs.getD 6 0 &&&
    (bs.getD 5 0 ||| bs.getD 4 0 ||| bs.getD 3 0 ||| bs.getD 2 0 ||| bs.getD 1 0 ||| bs.getD 0 0)))
    == 2 ^ (2 ^ gens.length) - 1

theorem cfFoldl_xor_eq (l : List Nat) (a : Nat) :
    l.foldl Nat.xor a = a ^^^ l.foldl Nat.xor 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.xor a x)]
    have h0x : Nat.xor 0 x = x := by simp
    rw [h0x, ih x]
    exact Nat.xor_assoc a x _
theorem cfSelXor_of_sublist (gens s : List Nat) (h : s.Sublist gens) :
    ∃ m, m < 2 ^ gens.length ∧ cfSelXor gens m = s.foldl Nat.xor 0 := by
  induction gens generalizing s with
  | nil =>
    have : s = [] := by cases h with | slnil => rfl
    exact ⟨0, by simp, by simp [cfSelXor_nil, this]⟩
  | cons g gs ih =>
    cases h with
    | cons _ h =>
      obtain ⟨m, hm, hs⟩ := ih s h
      refine ⟨m, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      rw [cfSelXor_cons, Nat.testBit_lt_two_pow hm]
      simp [hs]
    | cons_cons _ h =>
      obtain ⟨m, hm, hs⟩ := ih _ h
      refine ⟨m + 2 ^ gs.length, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hmod : (m + 2 ^ gs.length) % 2 ^ gs.length = m := by
        rw [Nat.add_comm, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
      have hbit : (m + 2 ^ gs.length).testBit gs.length = true :=
        cfTestBit_pow_true _ _ (Nat.le_add_left _ _) (by
          rw [Nat.pow_succ]; omega)
      rw [cfSelXor_cons, hbit]
      simp only [if_true, List.foldl_cons]
      rw [cfSelXor_mod gs (m + 2 ^ gs.length), hmod, hs]
      have h0g : Nat.xor 0 g = g := by simp
      rw [h0g, cfFoldl_xor_eq _ g]; exact Nat.xor_comm _ _

theorem cfVal_replicate_zero (n i : Nat) : cfVal (List.replicate n 0) i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if (0 : Nat).testBit i then 1 else 0) + 2 * cfVal (List.replicate n 0) i = 0
    rw [ih]; simp

theorem cfCheckCert_sound (gens : List Nat) (t : Nat) (hc : cfCheckCert gens t = true)
    (s : List Nat) (hs : s.Sublist gens) :
    65 ≤ ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)).length := by
  obtain ⟨m, hm, hsel⟩ := cfSelXor_of_sublist gens s hs
  obtain ⟨bs, hbsdef⟩ : ∃ bs, bs = (List.range 256).foldl (fun bs j => cfAddMask bs (cfLane2 j gens t)) (List.replicate 9 0) := ⟨_, rfl⟩
  have hlen : bs.length = 9 := by
    rw [hbsdef]
    have : ∀ (l : List Nat) (bs : List Nat), bs.length = 9 →
        (l.foldl (fun bs j => cfAddMask bs (cfLane2 j gens t)) bs).length = 9 := by
      intro l
      induction l with
      | nil => intro bs h; exact h
      | cons j l ih => intro bs h; exact ih _ (by rw [cfAddMask_length, h])
    exact this _ _ (by simp)
  have hval : cfVal bs m = ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)).length := by
    have h1 := cfFoldl_addMask_val ((List.range 256).map (fun j => cfLane2 j gens t))
      (List.replicate 9 0) m (by simp) (by rw [cfVal_replicate_zero, List.length_map, List.length_range]; decide)
    have hfold : bs = ((List.range 256).map (fun j => cfLane2 j gens t)).foldl cfAddMask (List.replicate 9 0) := by
      rw [hbsdef, List.foldl_map]
    have hfilter : ((List.range 256).filter ((fun x => x.testBit m) ∘ (fun j => cfLane2 j gens t)))
        = ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)) :=
      List.filter_congr (fun j _ => by
        simp only [Function.comp_apply]
        rw [cfLane2_spec j gens t m hm, hsel])
    rw [hfold, h1, cfVal_replicate_zero, Nat.zero_add, List.filter_map, List.length_map, hfilter]
  -- extract bits from check
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rfl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
    match bs, hlen with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rfl⟩
  have hc2 : (b8 ||| b7 ||| (b6 &&& (b5 ||| b4 ||| b3 ||| b2 ||| b1 ||| b0))) == 2 ^ (2 ^ gens.length) - 1 := by
    have h := hc
    simp only [cfCheckCert] at h
    rw [← hbsdef] at h
    exact h
  simp only [beq_iff_eq] at hc2
  have hc := hc2
  have hbit := congrArg (fun x => x.testBit m) hc
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hm, decide_true] at hbit
  simp only [cfVal_cons, cfVal_nil] at hval
  rw [← hval]
  have hb : ∀ b : Nat, (if b.testBit m then 1 else 0) ≤ 1 := by
    intro b; split <;> simp
  have hb1 : ∀ b : Nat, b.testBit m = true → (if b.testBit m then 1 else 0) = 1 := by
    intro b h; rw [h]; simp
  have hbit2 : (b8.testBit m = true ∨ b7.testBit m = true) ∨
      b6.testBit m = true ∧
        (((((b5.testBit m = true ∨ b4.testBit m = true) ∨ b3.testBit m = true) ∨
            b2.testBit m = true) ∨ b1.testBit m = true) ∨ b0.testBit m = true) := by
    simpa [Bool.or_eq_true, Bool.and_eq_true] using hbit
  have h0 := hb b0; have h1 := hb b1; have h2 := hb b2; have h3 := hb b3
  have h4 := hb b4; have h5 := hb b5; have h6 := hb b6; have h7 := hb b7
  have h8 := hb b8
  rcases hbit2 with (h | h) | ⟨h6t, h⟩
  · have := hb1 b8 h; omega
  · have := hb1 b7 h; omega
  · have h6v := hb1 b6 h6t
    rcases h with ((((h|h)|h)|h)|h)|h
    · have := hb1 b5 h; omega
    · have := hb1 b4 h; omega
    · have := hb1 b3 h; omega
    · have := hb1 b2 h; omega
    · have := hb1 b1 h; omega
    · have := hb1 b0 h; omega

theorem cfCase (gens basis : List Nat) (n0 k : Nat) (s : List Nat) (hs : s.Sublist gens)
    (hc : cfCheckCert gens (n0 ^^^ (List.foldl (fun p b => (p.1 / 2, if p.1 % 2 = 1 then p.2 ^^^ b else p.2)) (k, 0) basis).2) = true) :
    65 ≤ ((List.range 256).filter (fun i => ((n0 ^^^ (List.foldl (fun p b => (p.1 / 2, if p.1 % 2 = 1 then p.2 ^^^ b else p.2)) (k, 0) basis).2) ^^^ s.foldl Nat.xor 0).testBit i)).length :=
  cfCheckCert_sound gens _ hc s hs


theorem main : Isle.Stmt.L_0bc994747114 := by
  unfold Isle.Stmt.L_0bc994747114
  intro x hx1 hx2 s hs
  obtain ⟨gens, hgens⟩ : ∃ g : List Nat, g = [4806928565771758678021366530187991681913716009819052842253267899084130242565, 9161241831906654041465466133746422422509221263440577682579100672841359065640, 108979230886125147320321974231293187976517631095423964870634893971434278752015, 2883538423520187857057058325012609082719479568528648703108437128325462646790, 86929212052365198108925836785970112454560352480103220707066542590937958976515, 15438945229844829611999422014944686817259529051803759107987604589907479660680, 28938334163764908300074628853088656203442332254746459035745642115156181224, 116724066393846301395645331184041514650237792231658415236568030618982352909, 7712287437983911719044304109012822888550835103078053978375711839132003099648, 61786865568958744775782386274711736630179193276579723420819144818520538234913, 32121946573600403297010248007472262280486805009983588618364308514355638470693, 29852928837321137744582563896384074441331519630475100577572181685468900917309, 5428921037830294857148530746192400093924464394162493422178379219333508268434, 101318299155056891490054444001238721065374614738358187089223399685452855279744, 73108609123273673678395645563227054977615410742841686813289422208245550068817, 2757282605701485531435284315355369831492624245533454084986349386969787728459, 268617856727268347972597368277120863924116691572580683872836014359476962055, 60080651235809898518871550853083221269939129970529395340587946429872737886337, 8313131480448575327892967095036015505642602901628690587011127038364356744277, 308150903121155620016479234146846095435235189334042205996075942530156462089, 13377310095279433662854676109041089418183026464404124163906159045413834139, 56566740472401403084449789408578169122624130199740804990450152332248223781, 6843554596129277125417316367686581765508708803651494139805240761235936542917] := ⟨_, rfl⟩
  obtain ⟨basis, hbasis⟩ : ∃ g : List Nat, g = [115792089237316195423570985008687907853269984665640564039457584007913129639935, 77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 1347458134737918521694817376599729443061414211080245454780936020434288640, 9276088634045816073006231879036568200325769800910486820594908264603869849665, 92272173121533819002387803833325732564188623732967170124099493877451728106240] := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ g : Nat, g = 77899781555780712087428354663863749943532708844197633240336902023440281154758 := ⟨_, rfl⟩
  rw [← hgens] at hs
  rw [← hbasis, ← hn0]
  have hcases : x = 1216 ∨ x = 1217 ∨ x = 1218 ∨ x = 1219 ∨ x = 1220 ∨ x = 1221 ∨ x = 1222 ∨ x = 1223 ∨ x = 1224 ∨ x = 1225 ∨ x = 1226 ∨ x = 1227 ∨ x = 1228 ∨ x = 1229 ∨ x = 1230 ∨ x = 1231 ∨ x = 1232 ∨ x = 1233 ∨ x = 1234 ∨ x = 1235 ∨ x = 1236 ∨ x = 1237 ∨ x = 1238 ∨ x = 1239 ∨ x = 1240 ∨ x = 1241 ∨ x = 1242 ∨ x = 1243 ∨ x = 1244 ∨ x = 1245 ∨ x = 1246 ∨ x = 1247 ∨ x = 1248 ∨ x = 1249 ∨ x = 1250 ∨ x = 1251 ∨ x = 1252 ∨ x = 1253 ∨ x = 1254 ∨ x = 1255 ∨ x = 1256 ∨ x = 1257 ∨ x = 1258 ∨ x = 1259 ∨ x = 1260 ∨ x = 1261 ∨ x = 1262 ∨ x = 1263 ∨ x = 1264 ∨ x = 1265 ∨ x = 1266 ∨ x = 1267 ∨ x = 1268 ∨ x = 1269 := by omega
  cases hcases with
  | inl hk =>
    subst hk
    exact cfCase gens basis n0 1216 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
  | inr hcases =>
    cases hcases with
    | inl hk =>
      subst hk
      exact cfCase gens basis n0 1217 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
    | inr hcases =>
      cases hcases with
      | inl hk =>
        subst hk
        exact cfCase gens basis n0 1218 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
      | inr hcases =>
        cases hcases with
        | inl hk =>
          subst hk
          exact cfCase gens basis n0 1219 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
        | inr hcases =>
          cases hcases with
          | inl hk =>
            subst hk
            exact cfCase gens basis n0 1220 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
          | inr hcases =>
            cases hcases with
            | inl hk =>
              subst hk
              exact cfCase gens basis n0 1221 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
            | inr hcases =>
              cases hcases with
              | inl hk =>
                subst hk
                exact cfCase gens basis n0 1222 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
              | inr hcases =>
                cases hcases with
                | inl hk =>
                  subst hk
                  exact cfCase gens basis n0 1223 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                | inr hcases =>
                  cases hcases with
                  | inl hk =>
                    subst hk
                    exact cfCase gens basis n0 1224 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                  | inr hcases =>
                    cases hcases with
                    | inl hk =>
                      subst hk
                      exact cfCase gens basis n0 1225 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                    | inr hcases =>
                      cases hcases with
                      | inl hk =>
                        subst hk
                        exact cfCase gens basis n0 1226 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                      | inr hcases =>
                        cases hcases with
                        | inl hk =>
                          subst hk
                          exact cfCase gens basis n0 1227 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                        | inr hcases =>
                          cases hcases with
                          | inl hk =>
                            subst hk
                            exact cfCase gens basis n0 1228 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                          | inr hcases =>
                            cases hcases with
                            | inl hk =>
                              subst hk
                              exact cfCase gens basis n0 1229 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                            | inr hcases =>
                              cases hcases with
                              | inl hk =>
                                subst hk
                                exact cfCase gens basis n0 1230 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                              | inr hcases =>
                                cases hcases with
                                | inl hk =>
                                  subst hk
                                  exact cfCase gens basis n0 1231 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                | inr hcases =>
                                  cases hcases with
                                  | inl hk =>
                                    subst hk
                                    exact cfCase gens basis n0 1232 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                  | inr hcases =>
                                    cases hcases with
                                    | inl hk =>
                                      subst hk
                                      exact cfCase gens basis n0 1233 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                    | inr hcases =>
                                      cases hcases with
                                      | inl hk =>
                                        subst hk
                                        exact cfCase gens basis n0 1234 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                      | inr hcases =>
                                        cases hcases with
                                        | inl hk =>
                                          subst hk
                                          exact cfCase gens basis n0 1235 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                        | inr hcases =>
                                          cases hcases with
                                          | inl hk =>
                                            subst hk
                                            exact cfCase gens basis n0 1236 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                          | inr hcases =>
                                            cases hcases with
                                            | inl hk =>
                                              subst hk
                                              exact cfCase gens basis n0 1237 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                            | inr hcases =>
                                              cases hcases with
                                              | inl hk =>
                                                subst hk
                                                exact cfCase gens basis n0 1238 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                              | inr hcases =>
                                                cases hcases with
                                                | inl hk =>
                                                  subst hk
                                                  exact cfCase gens basis n0 1239 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                | inr hcases =>
                                                  cases hcases with
                                                  | inl hk =>
                                                    subst hk
                                                    exact cfCase gens basis n0 1240 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                  | inr hcases =>
                                                    cases hcases with
                                                    | inl hk =>
                                                      subst hk
                                                      exact cfCase gens basis n0 1241 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                    | inr hcases =>
                                                      cases hcases with
                                                      | inl hk =>
                                                        subst hk
                                                        exact cfCase gens basis n0 1242 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                      | inr hcases =>
                                                        cases hcases with
                                                        | inl hk =>
                                                          subst hk
                                                          exact cfCase gens basis n0 1243 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                        | inr hcases =>
                                                          cases hcases with
                                                          | inl hk =>
                                                            subst hk
                                                            exact cfCase gens basis n0 1244 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                          | inr hcases =>
                                                            cases hcases with
                                                            | inl hk =>
                                                              subst hk
                                                              exact cfCase gens basis n0 1245 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                            | inr hcases =>
                                                              cases hcases with
                                                              | inl hk =>
                                                                subst hk
                                                                exact cfCase gens basis n0 1246 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                              | inr hcases =>
                                                                cases hcases with
                                                                | inl hk =>
                                                                  subst hk
                                                                  exact cfCase gens basis n0 1247 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                | inr hcases =>
                                                                  cases hcases with
                                                                  | inl hk =>
                                                                    subst hk
                                                                    exact cfCase gens basis n0 1248 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                  | inr hcases =>
                                                                    cases hcases with
                                                                    | inl hk =>
                                                                      subst hk
                                                                      exact cfCase gens basis n0 1249 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                    | inr hcases =>
                                                                      cases hcases with
                                                                      | inl hk =>
                                                                        subst hk
                                                                        exact cfCase gens basis n0 1250 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                      | inr hcases =>
                                                                        cases hcases with
                                                                        | inl hk =>
                                                                          subst hk
                                                                          exact cfCase gens basis n0 1251 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                        | inr hcases =>
                                                                          cases hcases with
                                                                          | inl hk =>
                                                                            subst hk
                                                                            exact cfCase gens basis n0 1252 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                          | inr hcases =>
                                                                            cases hcases with
                                                                            | inl hk =>
                                                                              subst hk
                                                                              exact cfCase gens basis n0 1253 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                            | inr hcases =>
                                                                              cases hcases with
                                                                              | inl hk =>
                                                                                subst hk
                                                                                exact cfCase gens basis n0 1254 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                              | inr hcases =>
                                                                                cases hcases with
                                                                                | inl hk =>
                                                                                  subst hk
                                                                                  exact cfCase gens basis n0 1255 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                | inr hcases =>
                                                                                  cases hcases with
                                                                                  | inl hk =>
                                                                                    subst hk
                                                                                    exact cfCase gens basis n0 1256 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                  | inr hcases =>
                                                                                    cases hcases with
                                                                                    | inl hk =>
                                                                                      subst hk
                                                                                      exact cfCase gens basis n0 1257 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                    | inr hcases =>
                                                                                      cases hcases with
                                                                                      | inl hk =>
                                                                                        subst hk
                                                                                        exact cfCase gens basis n0 1258 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                      | inr hcases =>
                                                                                        cases hcases with
                                                                                        | inl hk =>
                                                                                          subst hk
                                                                                          exact cfCase gens basis n0 1259 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                        | inr hcases =>
                                                                                          cases hcases with
                                                                                          | inl hk =>
                                                                                            subst hk
                                                                                            exact cfCase gens basis n0 1260 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                          | inr hcases =>
                                                                                            cases hcases with
                                                                                            | inl hk =>
                                                                                              subst hk
                                                                                              exact cfCase gens basis n0 1261 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                            | inr hcases =>
                                                                                              cases hcases with
                                                                                              | inl hk =>
                                                                                                subst hk
                                                                                                exact cfCase gens basis n0 1262 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                              | inr hcases =>
                                                                                                cases hcases with
                                                                                                | inl hk =>
                                                                                                  subst hk
                                                                                                  exact cfCase gens basis n0 1263 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                | inr hcases =>
                                                                                                  cases hcases with
                                                                                                  | inl hk =>
                                                                                                    subst hk
                                                                                                    exact cfCase gens basis n0 1264 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                  | inr hcases =>
                                                                                                    cases hcases with
                                                                                                    | inl hk =>
                                                                                                      subst hk
                                                                                                      exact cfCase gens basis n0 1265 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                    | inr hcases =>
                                                                                                      cases hcases with
                                                                                                      | inl hk =>
                                                                                                        subst hk
                                                                                                        exact cfCase gens basis n0 1266 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                      | inr hcases =>
                                                                                                        cases hcases with
                                                                                                        | inl hk =>
                                                                                                          subst hk
                                                                                                          exact cfCase gens basis n0 1267 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                        | inr hcases =>
                                                                                                          cases hcases with
                                                                                                          | inl hk =>
                                                                                                            subst hk
                                                                                                            exact cfCase gens basis n0 1268 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                                                                          | inr hcases =>
                                                                                                            have hk : x = 1269 := hcases
                                                                                                            subst hk
                                                                                                            exact cfCase gens basis n0 1269 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
