noncomputable def valm : List Nat → Nat → Nat
  | [], _ => 0
  | x::xs, m => (x.testBit m).toNat + 2 * valm xs m
noncomputable def incr : List Nat → Nat → List Nat
  | [], _ => []
  | x::xs, c => (x ^^^ c) :: incr xs (x &&& c)
theorem incr_le (cs : List Nat) (c m : Nat) :
    valm (incr cs c) m ≤ valm cs m + (c.testBit m).toNat := by
  induction cs generalizing c with
  | nil => simp [incr, valm]
  | cons x xs ih =>
    have h := ih (x &&& c)
    simp only [incr, valm, Nat.testBit_xor, Nat.testBit_and] at h ⊢
    cases hx : x.testBit m <;> cases hc : c.testBit m <;> simp_all <;> omega
theorem cnt_le (L : List Nat) (cs : List Nat) (m : Nat) :
    valm (L.foldl incr cs) m ≤ valm cs m + L.countP (fun s => s.testBit m) := by
  induction L generalizing cs with
  | nil => simp
  | cons s L ih =>
    have h1 := ih (incr cs s)
    have h2 := incr_le cs s m
    simp only [List.foldl_cons, List.countP_cons]
    cases hs : s.testBit m <;> simp [hs] at h2 ⊢ <;> omega
noncomputable def thr : List Nat → Nat
  | [c0,c1,c2,c3,c4,c5,c6,c7,c8] => c8 ||| c7 ||| (c6 &&& (c5 ||| c4 ||| c3 ||| c2 ||| c1 ||| c0))
  | _ => 0
theorem thr_ge (cs : List Nat) (m : Nat) (h : (thr cs).testBit m = true) : 65 ≤ valm cs m := by
  unfold thr at h
  split at h
  · simp only [Nat.testBit_or, Nat.testBit_and] at h
    simp only [valm]
    revert h
    rename_i c0 c1 c2 c3 c4 c5 c6 c7 c8
    cases c0.testBit m <;> cases c1.testBit m <;> cases c2.testBit m <;> cases c3.testBit m <;>
    cases c4.testBit m <;> cases c5.testBit m <;> cases c6.testBit m <;> cases c7.testBit m <;>
    cases c8.testBit m <;> simp
  · simp at h
noncomputable def step (b : Bool) (n s : Nat) : Nat := s ||| ((if b then s ^^^ (2^n-1) else s) <<< n)
noncomputable def sl (j : Nat) : List Nat → Nat → Nat
  | [], t => (t.testBit j).toNat
  | g::gs, t => step (g.testBit j) (2^gs.length) (sl j gs t)
theorem foldl_xor (s : List Nat) (a : Nat) : s.foldl Nat.xor a = a ^^^ s.foldl Nat.xor 0 := by
  induction s generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a.xor x), ih (Nat.xor 0 x)]
    show (a ^^^ x) ^^^ _ = a ^^^ ((0 ^^^ x) ^^^ _)
    simp [Nat.xor_assoc]
theorem sl_lt (j : Nat) (gens : List Nat) (t : Nat) : sl j gens t < 2^(2^gens.length) := by
  induction gens with
  | nil => simp only [sl]; cases t.testBit j <;> simp
  | cons g gs ih =>
    simp only [sl, step, List.length_cons, pow_succ]
    have hN : 0 < 2^gs.length := Nat.pos_of_ne_zero (by positivity)
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.shiftLeft_eq, show 2^gs.length * 2 = 2^gs.length + 2^gs.length by omega, pow_add]
      apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _) (by positivity)
      split
      · exact Nat.xor_lt_two_pow ih (Nat.sub_lt (by positivity) (by norm_num))
      · exact ih
theorem sl_spec (gens : List Nat) (t : Nat) (s : List Nat) (h : s.Sublist gens) :
    ∃ m, m < 2^gens.length ∧ ∀ j, (sl j gens t).testBit m = (t ^^^ s.foldl Nat.xor 0).testBit j := by
  induction h with
  | slnil => exact ⟨0, by simp, fun j => by simp [sl]; cases t.testBit j <;> simp⟩
  | @cons s gs g _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨m, by simp only [List.length_cons, pow_succ]; omega, fun j => ?_⟩
    simp only [sl, step, Nat.testBit_or, Nat.testBit_shiftLeft, hs]
    have : ¬ (m ≥ 2^gs.length) := by omega
    simp [this]
  | @cons_cons s gs g _ ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨m + 2^gs.length, by simp only [List.length_cons, pow_succ]; omega, fun j => ?_⟩
    have h0 : (sl j gs t).testBit (m + 2^gs.length) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (sl_lt j gs t) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [sl, step, Nat.testBit_or, Nat.testBit_shiftLeft, h0, List.foldl_cons]
    rw [foldl_xor s (Nat.xor 0 g)]
    show _ = (t ^^^ ((0 ^^^ g) ^^^ _)).testBit j
    have hge : m + 2^gs.length ≥ 2^gs.length := by omega
    simp only [hge, Nat.add_sub_cancel, decide_true, Bool.true_and, Bool.false_or, Nat.zero_xor, Nat.testBit_xor]
    cases hg : g.testBit j
    · simp [hs]
    · simp [hs, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hm]
noncomputable def check (gens : List Nat) (t : Nat) : Bool :=
  (thr (((List.range 256).map (fun j => sl j gens t)).foldl incr [0,0,0,0,0,0,0,0,0]) &&& (2^(2^gens.length) - 1))
    == (2^(2^gens.length) - 1)
theorem bsmain (gens : List Nat) (t : Nat) (hc : check gens t = true) (s : List Nat) (h : s.Sublist gens) :
    65 ≤ ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)).length := by
  obtain ⟨m, hm, hs⟩ := sl_spec gens t s h
  simp only [check, beq_iff_eq] at hc
  have h1 := congrArg (fun x => x.testBit m) hc
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hm, decide_true, Bool.and_true] at h1
  have h2 := thr_ge _ m h1
  have h3 := cnt_le ((List.range 256).map (fun j => sl j gens t)) [0,0,0,0,0,0,0,0,0] m
  have h4 : valm [0,0,0,0,0,0,0,0,0] m = 0 := by simp [valm]
  rw [h4, List.countP_map] at h3
  rw [← List.countP_eq_length_filter]
  have h5 : List.countP ((fun s => s.testBit m) ∘ fun j => sl j gens t) (List.range 256)
      = List.countP (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i) (List.range 256) := by
    apply List.countP_congr; intro j _; simp [hs]
  omega
noncomputable def W (gens : List Nat) (t : Nat) : Prop :=
  ∀ s : List Nat, s.Sublist gens → 65 ≤ ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)).length
theorem W_split (g : Nat) (gens : List Nat) (t : Nat) (h0 : W gens t) (h1 : W gens (t ^^^ g)) : W (g :: gens) t := by
  intro s hs
  cases hs with
  | cons _ h => exact h0 s h
  | cons_cons _ h =>
    rename_i s'
    have := h1 s' h
    simp only [List.foldl_cons]
    rw [foldl_xor s' (Nat.xor 0 g)]
    show 65 ≤ (List.filter (fun i => (t ^^^ ((0 ^^^ g) ^^^ List.foldl Nat.xor 0 s')).testBit i) (List.range 256)).length
    rw [Nat.zero_xor, ← Nat.xor_assoc]; exact this
noncomputable def checkAll : List Nat → List Nat → Nat → Bool
  | [], lo, t => check lo t
  | g :: mid, lo, t => checkAll mid lo t && checkAll mid lo (t ^^^ g)
theorem W_of_checkAll (mid lo : List Nat) (t : Nat) (h : checkAll mid lo t = true) : W (mid ++ lo) t := by
  induction mid generalizing t with
  | nil => exact fun s hs => bsmain lo t h s hs
  | cons g mid ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    exact W_split g (mid ++ lo) t (ih t h.1) (ih (t ^^^ g) h.2)


def G : List Nat := [4806928565771758678021366530187991681913716009819052842253267899084130242565, 9161241831906654041465466133746422422509221263440577682579100672841359065640, 108979230886125147320321974231293187976517631095423964870634893971434278752015, 2883538423520187857057058325012609082719479568528648703108437128325462646790, 86929212052365198108925836785970112454560352480103220707066542590937958976515, 15438945229844829611999422014944686817259529051803759107987604589907479660680, 28938334163764908300074628853088656203442332254746459035745642115156181224, 116724066393846301395645331184041514650237792231658415236568030618982352909, 7712287437983911719044304109012822888550835103078053978375711839132003099648, 61786865568958744775782386274711736630179193276579723420819144818520538234913, 32121946573600403297010248007472262280486805009983588618364308514355638470693, 29852928837321137744582563896384074441331519630475100577572181685468900917309, 5428921037830294857148530746192400093924464394162493422178379219333508268434, 101318299155056891490054444001238721065374614738358187089223399685452855279744, 73108609123273673678395645563227054977615410742841686813289422208245550068817, 2757282605701485531435284315355369831492624245533454084986349386969787728459, 268617856727268347972597368277120863924116691572580683872836014359476962055, 60080651235809898518871550853083221269939129970529395340587946429872737886337, 8313131480448575327892967095036015505642602901628690587011127038364356744277, 308150903121155620016479234146846095435235189334042205996075942530156462089, 13377310095279433662854676109041089418183026464404124163906159045413834139, 56566740472401403084449789408578169122624130199740804990450152332248223781, 6843554596129277125417316367686581765508708803651494139805240761235936542917]
theorem main : Isle.Stmt.L_ab7fadb80be4 := by
  unfold Isle.Stmt.L_ab7fadb80be4
  have key : ∀ k t : ℕ, 77899781555780712087428354663863749943532708844197633240336902023440281154758 ^^^ (List.foldl (fun (p : ℕ × ℕ) (g : ℕ) => (p.1 / 2, if p.1 % 2 = 1 then p.2 ^^^ g else p.2)) (k, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 1347458134737918521694817376599729443061414211080245454780936020434288640, 9276088634045816073006231879036568200325769800910486820594908264603869849665, 92272173121533819002387803833325732564188623732967170124099493877451728106240]).2 = t →
      (∀ s : List ℕ, s.Sublist G → 65 ≤ ((List.range 256).filter (fun i => (t ^^^ s.foldl Nat.xor 0).testBit i)).length) →
      ∀ s : List ℕ, s.Sublist G → 65 ≤ ((List.range 256).filter (fun i => ((77899781555780712087428354663863749943532708844197633240336902023440281154758 ^^^ (List.foldl (fun (p : ℕ × ℕ) (g : ℕ) => (p.1 / 2, if p.1 % 2 = 1 then p.2 ^^^ g else p.2)) (k, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 1347458134737918521694817376599729443061414211080245454780936020434288640, 9276088634045816073006231879036568200325769800910486820594908264603869849665, 92272173121533819002387803833325732564188623732967170124099493877451728106240]).2) ^^^ s.foldl Nat.xor 0).testBit i)).length := by
    intro k t e h
    subst e
    exact h
  intro k hlo hhi
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 1963 ∨ k = 1964 ∨ k = 1965 ∨ k = 1966 ∨ k = 1967 ∨ k = 1968 ∨ k = 1969 ∨ k = 1970 ∨ k = 1971 ∨ k = 1972 ∨ k = 1973 ∨ k = 1974 ∨ k = 1975 ∨ k = 1976 := by omega
  · exact key 1963 102621603033264624752016811038927222837777943232988449781552594511213888551202 (by decide +kernel) (W_of_checkAll [] G 102621603033264624752016811038927222837777943232988449781552594511213888551202 (by decide +kernel))
  · exact key 1964 55847145671737619139292426938429326244448490871462158252488973184681906905275 (by decide +kernel) (W_of_checkAll [] G 55847145671737619139292426938429326244448490871462158252488973184681906905275 (by decide +kernel))
  · exact key 1965 59944943565578576284278558070258581608821493794178405786968610823231222734660 (by decide +kernel) (W_of_checkAll [] G 59944943565578576284278558070258581608821493794178405786968610823231222734660 (by decide +kernel))
  · exact key 1966 94906134239558326006903104592912571512422261515092617412749183417708296997393 (by decide +kernel) (W_of_checkAll [] G 94906134239558326006903104592912571512422261515092617412749183417708296997393 (by decide +kernel))
  · exact key 1967 20885954997757869416667880415775336340847723150547946626708400590204832642542 (by decide +kernel) (W_of_checkAll [] G 20885954997757869416667880415775336340847723150547946626708400590204832642542 (by decide +kernel))
  · exact key 1968 83346803639397508793367747909597607480000737947030556025016247364116117021575 (by decide +kernel) (W_of_checkAll [] G 83346803639397508793367747909597607480000737947030556025016247364116117021575 (by decide +kernel))
  · exact key 1969 32445285597918686630203237099090300373269246718610008014441336643797012618360 (by decide +kernel) (W_of_checkAll [] G 32445285597918686630203237099090300373269246718610008014441336643797012618360 (by decide +kernel))
  · exact key 1970 8562505491170921174487466316634971558320279133816296134845221467766254455085 (by decide +kernel) (W_of_checkAll [] G 8562505491170921174487466316634971558320279133816296134845221467766254455085 (by decide +kernel))
  · exact key 1971 107229583746145274249083518692052936294949705531824267904612362540146875184850 (by decide +kernel) (W_of_checkAll [] G 107229583746145274249083518692052936294949705531824267904612362540146875184850 (by decide +kernel))
  · exact key 1972 52709152383883053989642226440950183056975474559829242914420278922663180218187 (by decide +kernel) (W_of_checkAll [] G 52709152383883053989642226440950183056975474559829242914420278922663180218187 (by decide +kernel))
  · exact key 1973 63082936853433141433928758567737724796294510105811321125037305085249949421748 (by decide +kernel) (W_of_checkAll [] G 63082936853433141433928758567737724796294510105811321125037305085249949421748 (by decide +kernel))
  · exact key 1974 100475237481836995259874981013301263071823534237904161736567986061993982494177 (by decide +kernel) (W_of_checkAll [] G 100475237481836995259874981013301263071823534237904161736567986061993982494177 (by decide +kernel))
  · exact key 1975 15316851755479200163696003995386644781446450427736402302889597945919147145758 (by decide +kernel) (W_of_checkAll [] G 15316851755479200163696003995386644781446450427736402302889597945919147145758 (by decide +kernel))
  · exact key 1976 32885320591593216381468339257417244117714112048183973297495601690657899778935 (by decide +kernel) (W_of_checkAll [] G 32885320591593216381468339257417244117714112048183973297495601690657899778935 (by decide +kernel))
