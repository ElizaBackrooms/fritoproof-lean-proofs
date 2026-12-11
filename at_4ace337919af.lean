-- proofminer contest5 proof at_4ace337919af on lm_f3df81a53554, verified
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


theorem main : Isle.Stmt.L_f3df81a53554 := by
  unfold Isle.Stmt.L_f3df81a53554
  intro x hx1 hx2 s hs
  obtain ⟨gens, hgens⟩ : ∃ g : List Nat, g = [61544704810841381212718287200766859780599681387077558673362271996757452853640, 2544298596690123714825557490575742727652623588486557238172542031849712885765, 72653859897751369677250045617291130349086841632630070424279673659671445832965, 29515318804992920724101081187662914855034342328109686066284147682025054213140, 36468279887208196924152366018439793570960569168712194100926540468743035290890, 424146847016964198051836658669663962390907145361147087055784441505041616640, 28938334163764908300074628853088656203442332254746459035745642115156181224, 116724066393846301395645331184041514650237792231658415236568030618982352909, 108576287786323760918557250099230830166533733440165621662256429387817122010120, 101318299155056891490054444001238721065374614738358187089223399685452855279744, 87753192672046172466354875218318234741093354276189712133424173792221671989761, 9727379345971310790622259564593144649970081632559613009789682894926563868845, 7259318924343580174242348281415542477346379712461141125092410240788366198150, 2659222259068340199063742553618108906589223114906247029615986110906443977277, 3845930004692042136508166500814226915375622326455093759539227653307795767445, 3675154238114229592059580755481089567251199034584010283856951004187735623051, 232037264911976110339746935872369027540521622436663232112743677974871547923, 25337043289064799812420519622639904227505034842219362478694361765207735838977, 58047113740000817674549288813469802212982724381227542009388725477961204596737, 17280655319770571589122200485713046576387467578935283695909943129789405866627, 65586080826208506919778766790206373446951346752500866791536282031292628471939, 31084648582578235156482282564301794343359327806712286396797921698113050451017, 61610015840629653513522705422875850344674492961558439544019466752852174047337] := ⟨_, rfl⟩
  obtain ⟨basis, hbasis⟩ : ∃ g : List Nat, g = [0, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 8173933390421077036935949137577901332864931517312924473371061942306534950020, 40867172617839159650033137220041603734289132869177094785553538494362298636890, 1696504789926253211676783181940786280192308948215544714106664355878702989315] := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ g : Nat, g = 109489108607595781312426439679406048131202684847580869272659506983986888487198 := ⟨_, rfl⟩
  rw [← hgens] at hs
  rw [← hbasis, ← hn0]
  have hcases : x = 4032 ∨ x = 4033 ∨ x = 4034 ∨ x = 4035 ∨ x = 4036 ∨ x = 4037 ∨ x = 4038 ∨ x = 4039 ∨ x = 4040 ∨ x = 4041 ∨ x = 4042 ∨ x = 4043 ∨ x = 4044 ∨ x = 4045 ∨ x = 4046 ∨ x = 4047 ∨ x = 4048 ∨ x = 4049 ∨ x = 4050 ∨ x = 4051 ∨ x = 4052 ∨ x = 4053 ∨ x = 4054 ∨ x = 4055 ∨ x = 4056 ∨ x = 4057 ∨ x = 4058 ∨ x = 4059 ∨ x = 4060 ∨ x = 4061 ∨ x = 4062 ∨ x = 4063 := by omega
  cases hcases with
  | inl hk =>
    subst hk
    exact cfCase gens basis n0 4032 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
  | inr hcases =>
    cases hcases with
    | inl hk =>
      subst hk
      exact cfCase gens basis n0 4033 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
    | inr hcases =>
      cases hcases with
      | inl hk =>
        subst hk
        exact cfCase gens basis n0 4034 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
      | inr hcases =>
        cases hcases with
        | inl hk =>
          subst hk
          exact cfCase gens basis n0 4035 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
        | inr hcases =>
          cases hcases with
          | inl hk =>
            subst hk
            exact cfCase gens basis n0 4036 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
          | inr hcases =>
            cases hcases with
            | inl hk =>
              subst hk
              exact cfCase gens basis n0 4037 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
            | inr hcases =>
              cases hcases with
              | inl hk =>
                subst hk
                exact cfCase gens basis n0 4038 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
              | inr hcases =>
                cases hcases with
                | inl hk =>
                  subst hk
                  exact cfCase gens basis n0 4039 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                | inr hcases =>
                  cases hcases with
                  | inl hk =>
                    subst hk
                    exact cfCase gens basis n0 4040 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                  | inr hcases =>
                    cases hcases with
                    | inl hk =>
                      subst hk
                      exact cfCase gens basis n0 4041 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                    | inr hcases =>
                      cases hcases with
                      | inl hk =>
                        subst hk
                        exact cfCase gens basis n0 4042 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                      | inr hcases =>
                        cases hcases with
                        | inl hk =>
                          subst hk
                          exact cfCase gens basis n0 4043 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                        | inr hcases =>
                          cases hcases with
                          | inl hk =>
                            subst hk
                            exact cfCase gens basis n0 4044 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                          | inr hcases =>
                            cases hcases with
                            | inl hk =>
                              subst hk
                              exact cfCase gens basis n0 4045 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                            | inr hcases =>
                              cases hcases with
                              | inl hk =>
                                subst hk
                                exact cfCase gens basis n0 4046 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                              | inr hcases =>
                                cases hcases with
                                | inl hk =>
                                  subst hk
                                  exact cfCase gens basis n0 4047 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                | inr hcases =>
                                  cases hcases with
                                  | inl hk =>
                                    subst hk
                                    exact cfCase gens basis n0 4048 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                  | inr hcases =>
                                    cases hcases with
                                    | inl hk =>
                                      subst hk
                                      exact cfCase gens basis n0 4049 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                    | inr hcases =>
                                      cases hcases with
                                      | inl hk =>
                                        subst hk
                                        exact cfCase gens basis n0 4050 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                      | inr hcases =>
                                        cases hcases with
                                        | inl hk =>
                                          subst hk
                                          exact cfCase gens basis n0 4051 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                        | inr hcases =>
                                          cases hcases with
                                          | inl hk =>
                                            subst hk
                                            exact cfCase gens basis n0 4052 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                          | inr hcases =>
                                            cases hcases with
                                            | inl hk =>
                                              subst hk
                                              exact cfCase gens basis n0 4053 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                            | inr hcases =>
                                              cases hcases with
                                              | inl hk =>
                                                subst hk
                                                exact cfCase gens basis n0 4054 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                              | inr hcases =>
                                                cases hcases with
                                                | inl hk =>
                                                  subst hk
                                                  exact cfCase gens basis n0 4055 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                | inr hcases =>
                                                  cases hcases with
                                                  | inl hk =>
                                                    subst hk
                                                    exact cfCase gens basis n0 4056 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                  | inr hcases =>
                                                    cases hcases with
                                                    | inl hk =>
                                                      subst hk
                                                      exact cfCase gens basis n0 4057 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                    | inr hcases =>
                                                      cases hcases with
                                                      | inl hk =>
                                                        subst hk
                                                        exact cfCase gens basis n0 4058 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                      | inr hcases =>
                                                        cases hcases with
                                                        | inl hk =>
                                                          subst hk
                                                          exact cfCase gens basis n0 4059 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                        | inr hcases =>
                                                          cases hcases with
                                                          | inl hk =>
                                                            subst hk
                                                            exact cfCase gens basis n0 4060 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                          | inr hcases =>
                                                            cases hcases with
                                                            | inl hk =>
                                                              subst hk
                                                              exact cfCase gens basis n0 4061 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                            | inr hcases =>
                                                              cases hcases with
                                                              | inl hk =>
                                                                subst hk
                                                                exact cfCase gens basis n0 4062 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
                                                              | inr hcases =>
                                                                have hk : x = 4063 := hcases
                                                                subst hk
                                                                exact cfCase gens basis n0 4063 s hs (by rw [hgens, hn0, hbasis]; decide +kernel)
