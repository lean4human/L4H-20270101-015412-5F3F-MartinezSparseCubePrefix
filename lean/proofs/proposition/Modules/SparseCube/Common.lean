import Target

def SparseCube.boundedDigits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 10 :: SparseCube.boundedDigits k (n / 10)

theorem SparseCube.boundedDigits_eq {k n : Nat} (h : n < 10 ^ k) :
    SparseCube.boundedDigits k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [SparseCube.boundedDigits, hn]
  | succ k ih =>
    by_cases hn : n = 0
    · simp [SparseCube.boundedDigits, hn]
    · rw [SparseCube.boundedDigits, ite_eq_right hn, Nat.digits_eq_cons_digits_div (by decide) hn]
      congr 1
      apply ih
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)

def SparseCube.withinBudget (seen : List Nat) : List Nat → Bool
  | [] => decide (seen.length ≤ 3)
  | d :: ds =>
    if seen.length ≤ 3 then
      SparseCube.withinBudget (if d ∈ seen then seen else d :: seen) ds
    else false

theorem SparseCube.withinBudget_eq {seen digits : List Nat} (h : seen.Nodup) :
    SparseCube.withinBudget seen digits = decide ((seen ++ digits).toFinset.card ≤ 3) := by
  induction digits generalizing seen with
  | nil => simp [SparseCube.withinBudget, List.toFinset_card_of_nodup h]
  | cons d ds ih =>
    rw [SparseCube.withinBudget]
    split
    · by_cases hd : d ∈ seen
      · rw [ite_eq_left hd, ih h]
        congr 2
        congr 1
        ext a
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
        aesop
      · rw [ite_eq_right hd, ih (List.nodup_cons.mpr ⟨hd, h⟩)]
        congr 2
        congr 1
        ext a
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
        aesop
    · rename_i hlen
      symm
      apply decide_eq_false
      intro hc
      have hsubset : seen.toFinset ⊆ (seen ++ d :: ds).toFinset := by
        intro a ha
        exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ha))
      have hc' := (Finset.card_le_card hsubset).trans hc
      exact hlen (List.toFinset_card_of_nodup h ▸ hc')

theorem SparseCube.check_digits (digits : List Nat) :
    SparseCube.withinBudget [] digits = true ↔ digits.toFinset.card ≤ 3 := by
  rw [SparseCube.withinBudget_eq List.nodup_nil, List.nil_append, decide_eq_true_eq]

def SparseCube.checkRoot (r : Nat) : Bool :=
  r != 0 && r ^ 3 % 10 != 0 &&
    SparseCube.withinBudget [] (SparseCube.boundedDigits 25 (r ^ 3))

theorem SparseCube.checkRoot_iff {r : Nat} (h : r ≤ 100000001) :
    SparseCube.checkRoot r = true ↔ martinezCube r := by
  have hlarge : r ^ 3 < 10 ^ 25 := calc
    r ^ 3 ≤ 100000001 ^ 3 := Nat.pow_le_pow_left h 3
    _ < 10 ^ 25 := by decide
  simp [SparseCube.checkRoot, SparseCube.boundedDigits_eq hlarge, SparseCube.check_digits,
    martinezCube, cubeDigits, Nat.pos_iff_ne_zero, and_assoc]

def SparseCube.roots : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 36, 62, 92, 101, 173, 192, 211,
   888, 1001, 3543, 10001, 100001, 110011, 146796, 1000001, 10000001, 100000001]

def SparseCube.lowDigits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 10 :: SparseCube.lowDigits k (n / 10)

def SparseCube.screen (width root : Nat) : Bool :=
  (root ^ 3) % 10 != 0 &&
    SparseCube.withinBudget [] (SparseCube.lowDigits width (root ^ 3))

theorem SparseCube.lowDigits_congr {width n m : Nat}
    (h : n % 10 ^ width = m % 10 ^ width) :
    SparseCube.lowDigits width n = SparseCube.lowDigits width m := by
  induction width generalizing n m with
  | zero => rfl
  | succ width ih =>
    rw [pow_succ', mul_comm 10] at h
    have hd : 10 ∣ 10 ^ width * 10 := dvd_mul_left 10 (10 ^ width)
    have h₁ : n % 10 = m % 10 := by
      rw [← Nat.mod_mod_of_dvd n hd, h, Nat.mod_mod_of_dvd m hd]
    have h₂ : n / 10 % 10 ^ width = m / 10 % 10 ^ width := by
      rw [← Nat.mod_mul_left_div_self n 10 (10 ^ width),
        ← Nat.mod_mul_left_div_self m 10 (10 ^ width), h]
    simp [SparseCube.lowDigits, h₁, ih h₂]

theorem SparseCube.lowDigits_sublist {width n : Nat} (h : 10 ^ width ≤ n) :
    (SparseCube.lowDigits width n).Sublist (Nat.digits 10 n) := by
  induction width generalizing n with
  | zero => exact List.nil_sublist _
  | succ width ih =>
    have hp : 0 < 10 ^ (width + 1) := by positivity
    have hn : n ≠ 0 := by omega
    have hd : 10 ^ width ≤ n / 10 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
    rw [SparseCube.lowDigits, Nat.digits_eq_cons_digits_div (by decide) hn]
    exact (ih hd).cons_cons _

theorem SparseCube.residue_succ (x width : Nat) :
    x % 10 ^ (width + 1) = x % 10 ^ width + (x / 10 ^ width % 10) * 10 ^ width := by
  rw [pow_succ]
  have hd : 10 ^ width ∣ 10 ^ width * 10 := dvd_mul_right _ _
  have h := Nat.mod_add_div (x % (10 ^ width * 10)) (10 ^ width)
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self, mul_comm (10 ^ width)] at h
  exact h.symm

theorem SparseCube.screen_true {x r width : Nat} (hw : 1 ≤ width) (hw' : width ≤ 9)
    (hx : 1000 < x) (hr : x % 10 ^ width = r) (hc : martinezCube x) :
    SparseCube.screen width r = true := by
  have hcube : x ^ 3 % 10 ^ width = r ^ 3 % 10 ^ width := by
    apply Nat.ModEq.pow 3
    change x % 10 ^ width = r % 10 ^ width
    rw [← hr, Nat.mod_mod]
  have hten : 10 ∣ (10 : Nat) ^ width := dvd_pow_self 10 (by omega)
  have hlast : r ^ 3 % 10 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd _ hten, ← hcube, Nat.mod_mod_of_dvd _ hten]
    exact hc.2.1
  have hlarge : 10 ^ width ≤ x ^ 3 := calc
    10 ^ width ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) hw'
    _ = 1000 ^ 3 := by decide
    _ ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hsubset : (SparseCube.lowDigits width (x ^ 3)).toFinset ⊆ cubeDigits x := by
    intro a ha
    exact List.mem_toFinset.mpr ((SparseCube.lowDigits_sublist hlarge).subset
      (List.mem_toFinset.mp ha))
  have hcard := (Finset.card_le_card hsubset).trans hc.2.2
  simp only [SparseCube.screen, Bool.and_eq_true, bne_iff_ne, SparseCube.check_digits]
  exact ⟨hlast, SparseCube.lowDigits_congr hcube ▸ hcard⟩


theorem SparseCube.prefix_pairwise (limit : Nat) :
    (martinezPrefix limit).Pairwise (· < ·) := by
  rw [martinezPrefix, List.pairwise_filterMap, List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro a b hab c hc d hd
  split at hc
  · have hc' : c = a.succ ^ 3 := (Option.some.inj hc).symm
    subst c
    split at hd
    · have hd' : d = b.succ ^ 3 := (Option.some.inj hd).symm
      subst d
      exact Nat.pow_lt_pow_left (Nat.succ_lt_succ hab) (by decide)
    · contradiction
  · contradiction

theorem SparseCube.mem_prefix {c limit : Nat} :
    c ∈ martinezPrefix limit ↔ ∃ x, x ≤ limit ∧ martinezCube x ∧ c = x ^ 3 := by
  rw [martinezPrefix, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    split at hc
    · exact ⟨i.succ, List.mem_range.mp hi, by assumption, (Option.some.inj hc).symm⟩
    · contradiction
  · rintro ⟨x, hx, hgood, rfl⟩
    refine ⟨x, ?_, ite_eq_left hgood⟩
    cases x with
    | zero => exact (Nat.lt_irrefl 0 hgood.1).elim
    | succ i => exact List.mem_map.mpr ⟨i, List.mem_range.mpr hx, rfl⟩

theorem SparseCube.roots_pairwise : SparseCube.roots.Pairwise (· < ·) := by
  decide +kernel

theorem SparseCube.roots_good : ∀ r ∈ SparseCube.roots, martinezCube r := by
  have h : SparseCube.roots.all SparseCube.checkRoot = true := by
    decide +kernel
  intro r hr
  have hb : SparseCube.roots.all (fun x => decide (x ≤ 100000001)) = true := by
    decide +kernel
  exact (SparseCube.checkRoot_iff (of_decide_eq_true (List.all_eq_true.mp hb r hr))).mp
    (List.all_eq_true.mp h r hr)

def SparseCube.goodList (limit : Nat) : List Nat :=
  (SparseCube.roots.filter (fun r => decide (r ≤ limit))).map (· ^ 3)

theorem SparseCube.prefix_eq_goodList {limit : Nat}
    (hroots : ∀ x, x ≤ limit → martinezCube x → x ∈ SparseCube.roots) :
    martinezPrefix limit = SparseCube.goodList limit := by
  have hprefix := SparseCube.prefix_pairwise limit
  have hgood : (SparseCube.goodList limit).Pairwise (· < ·) := by
    rw [SparseCube.goodList, List.pairwise_map]
    exact (SparseCube.roots_pairwise.filter _).imp
      (fun h => Nat.pow_lt_pow_left h (by decide))
  apply List.Perm.eq_of_pairwise (fun a b _ _ ha hb => le_antisymm ha.le hb.le)
    hprefix hgood
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact hprefix.imp (fun h => ne_of_lt h)
  · exact hgood.imp (fun h => ne_of_lt h)
  ext c
  rw [List.mem_toFinset, List.mem_toFinset, SparseCube.mem_prefix, SparseCube.goodList,
    List.mem_map]
  constructor
  · rintro ⟨x, hx, hc, rfl⟩
    exact ⟨x, List.mem_filter.mpr ⟨hroots x hx hc, decide_eq_true hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hxle⟩ := List.mem_filter.mp hx
    exact ⟨x, of_decide_eq_true hxle, SparseCube.roots_good x hx, rfl⟩

theorem SparseCube.next_digit (r j m : Nat) (hm : 0 < m) (hdiv : 10 ∣ m) :
    (r + j * m) ^ 3 / m % 10 =
      (r ^ 3 / m % 10 + j * (3 * r ^ 2 % 10)) % 10 := by
  rw [show (r + j * m) ^ 3 =
      r ^ 3 + m * (j * (3 * r ^ 2) + m * (3 * r * j ^ 2 + m * j ^ 3)) by ring]
  rw [Nat.add_mul_div_left _ _ hm, ← Nat.add_assoc]
  obtain ⟨a, ha⟩ := hdiv
  have hcancel :
      (r ^ 3 / m + j * (3 * r ^ 2) + m * (3 * r * j ^ 2 + m * j ^ 3)) % 10 =
        (r ^ 3 / m + j * (3 * r ^ 2)) % 10 := by
    generalize r ^ 3 / m + j * (3 * r ^ 2) = x
    generalize 3 * r * j ^ 2 + m * j ^ 3 = y
    rw [ha, mul_assoc, Nat.add_mul_mod_self_left]
  rw [hcancel, Nat.mod_add_mod, Nat.add_mod (r ^ 3 / m), Nat.add_mod (r ^ 3 / m) (j * (3 * r ^ 2 % 10)), Nat.mul_mod_mod]

def SparseCube.addDigit (seen : List Nat) (digit : Nat) : List Nat :=
  if digit ∈ seen then seen else digit :: seen

theorem SparseCube.addDigit_nodup {seen : List Nat} (h : seen.Nodup) (digit : Nat) :
    (SparseCube.addDigit seen digit).Nodup := by
  by_cases hd : digit ∈ seen
  · simpa [SparseCube.addDigit, hd] using h
  · simp [SparseCube.addDigit, hd, h]

theorem SparseCube.addDigit_set (seen : List Nat) (digit : Nat) :
    (SparseCube.addDigit seen digit).toFinset = insert digit seen.toFinset := by
  ext d
  by_cases h : digit ∈ seen <;> simp [SparseCube.addDigit, h]

theorem SparseCube.lowDigits_succ (width n : Nat) :
    SparseCube.lowDigits (width + 1) n =
      SparseCube.lowDigits width n ++ [n / 10 ^ width % 10] := by
  induction width generalizing n with
  | zero => simp [SparseCube.lowDigits]
  | succ width ih =>

    change (n % 10 :: SparseCube.lowDigits (width + 1) (n / 10)) =
      (n % 10 :: SparseCube.lowDigits width (n / 10)) ++ [n / 10 ^ (width + 1) % 10]
    rw [ih, List.cons_append, Nat.div_div_eq_div_mul, pow_succ' 10 width]

theorem SparseCube.split_digits {width n : Nat} (h : 10 ^ width ≤ n) :
    Nat.digits 10 n = SparseCube.lowDigits width n ++ Nat.digits 10 (n / 10 ^ width) := by
  induction width generalizing n with
  | zero => simp [SparseCube.lowDigits]
  | succ width ih =>
    have hp : 0 < 10 ^ (width + 1) := by positivity
    have hn : n ≠ 0 := by omega
    have hd : 10 ^ width ≤ n / 10 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
    rw [Nat.digits_eq_cons_digits_div (by decide) hn, ih hd, SparseCube.lowDigits,
      List.cons_append, Nat.div_div_eq_div_mul, pow_succ']

def SparseCube.incremental (roots : List Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, modulus, r, seen =>
    r ≤ 1000 || !(SparseCube.withinBudget seen (SparseCube.boundedDigits 16 (r ^ 3 / modulus))) ||
      roots.contains r
  | depth + 1, modulus, r, seen =>
    let count := min 10 ((100000001 - r) / modulus + 1)
    let offset := r ^ 3 / modulus % 10
    let step := 3 * r ^ 2 % 10
    (List.range count).all fun digit =>
      let child := r + digit * modulus
      let next := SparseCube.addDigit seen ((offset + digit * step) % 10)
      next.length > 3 || SparseCube.incremental roots depth (modulus * 10) child next

def SparseCube.incStart (roots : List Nat) (width r : Nat) : Bool :=
  if 100000001 < r || r ^ 3 % 10 == 0 then true
  else
    let seen := (SparseCube.lowDigits width (r ^ 3)).dedup
    seen.length > 3 || SparseCube.incremental roots (9 - width) (10 ^ width) r seen

def SparseCube.incCert (width start count : Nat) : Bool :=
  (List.range' start count).all (SparseCube.incStart SparseCube.roots width)

theorem SparseCube.incremental_sound {x r depth width : Nat} {seen : List Nat}
    (hw₀ : 1 ≤ width) (hw : width + depth = 9) (hx : 1000 < x) (hmax : x ≤ 100000001)
    (hr : x % 10 ^ width = r) (hc : martinezCube x)
    (hn : seen.Nodup) (hseen : seen.toFinset = (SparseCube.lowDigits width (x ^ 3)).toFinset)
    (hs : SparseCube.incremental SparseCube.roots depth (10 ^ width) r seen = true) :
    x ∈ SparseCube.roots := by
  induction depth generalizing r width seen with
  | zero =>
    have he : x = r := by
      have he' : width = 9 := by omega
      rw [he', Nat.mod_eq_of_lt (show x < 10 ^ 9 by omega)] at hr
      exact hr
    have hw' : width = 9 := by omega
    have hlarge : 10 ^ width ≤ x ^ 3 := calc
      10 ^ width = 1000 ^ 3 := by rw [hw']; decide
      _ ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hsmall : x ^ 3 / 10 ^ width < 10 ^ 16 := by
      rw [hw']
      have hcu := Nat.pow_le_pow_left hmax 3
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      exact lt_of_le_of_lt hcu (by decide)
    have hcount : (seen ++ Nat.digits 10 (x ^ 3 / 10 ^ width)).toFinset.card ≤ 3 := by
      rw [List.toFinset_append, hseen, ← List.toFinset_append, ← SparseCube.split_digits hlarge]
      exact hc.2.2
    have hcheck : SparseCube.withinBudget seen
        (SparseCube.boundedDigits 16 (x ^ 3 / 10 ^ width)) = true := by
      rw [SparseCube.boundedDigits_eq hsmall, SparseCube.withinBudget_eq hn, decide_eq_true_eq]
      exact hcount
    rw [← he] at hs
    simp [SparseCube.incremental, Nat.not_le.mpr hx, hcheck] at hs
    exact hs
  | succ depth ih =>
    let digit := x / 10 ^ width % 10
    let child := r + digit * 10 ^ width
    have hchild : x % 10 ^ (width + 1) = child := by
      rw [SparseCube.residue_succ, hr]
    have hcle : child ≤ x := by rw [← hchild]; exact Nat.mod_le _ _
    have hd : digit < 10 := Nat.mod_lt _ (by decide)
    have hdp : 0 < (10 : Nat) ^ width := by positivity
    have hcount : digit < min 10 ((100000001 - r) / 10 ^ width + 1) := by
      have hprod : digit * 10 ^ width ≤ 100000001 - r := by
        change r + digit * 10 ^ width ≤ x at hcle
        omega
      have hdiv := (Nat.le_div_iff_mul_le hdp).2 hprod
      omega
    change (List.range (min 10 ((100000001 - r) / 10 ^ width + 1))).all _ = true at hs
    have hsub := List.all_eq_true.mp hs digit (List.mem_range.mpr hcount)
    have hmod : x ^ 3 % 10 ^ (width + 1) = child ^ 3 % 10 ^ (width + 1) := by
      apply Nat.ModEq.pow 3
      change x % 10 ^ (width + 1) = child % 10 ^ (width + 1)
      rw [← hchild, Nat.mod_mod]
    have hnxt : x ^ 3 / 10 ^ width % 10 = child ^ 3 / 10 ^ width % 10 := by
      simp only [pow_succ (10 : Nat) width] at hmod
      rw [← Nat.mod_mul_right_div_self (x ^ 3), ← Nat.mod_mul_right_div_self (child ^ 3), hmod]
    let next := SparseCube.addDigit seen (child ^ 3 / 10 ^ width % 10)
    have hn' : next.Nodup := SparseCube.addDigit_nodup hn _
    have hseen' : next.toFinset = (SparseCube.lowDigits (width + 1) (x ^ 3)).toFinset := by
      rw [SparseCube.lowDigits_succ, List.toFinset_append]
      simp [next, SparseCube.addDigit_set, hseen, hnxt, Finset.union_comm, Finset.singleton_union]
    have hlarge : 10 ^ (width + 1) ≤ x ^ 3 := calc
      10 ^ (width + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 1000 ^ 3 := by decide
      _ ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hsubset : next.toFinset ⊆ cubeDigits x := by
      rw [hseen']
      intro d hd'
      exact List.mem_toFinset.mpr ((SparseCube.lowDigits_sublist hlarge).subset
        (List.mem_toFinset.mp hd'))
    have hnk : next.length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup hn']
      exact (Finset.card_le_card hsubset).trans hc.2.2
    have hdiv : 10 ∣ (10 : Nat) ^ width := dvd_pow_self 10 (by omega)
    have hformula := SparseCube.next_digit r digit (10 ^ width) hdp hdiv
    simp only [← hformula] at hsub
    change (decide (next.length > 3) ||
      SparseCube.incremental SparseCube.roots depth (10 ^ width * 10) child next) = true at hsub
    simp [show ¬next.length > 3 by omega] at hsub
    exact ih (by omega) (by omega) hchild hn' hseen' (by rwa [pow_succ])

theorem SparseCube.incStart_sound {x r width : Nat} (hw : 1 ≤ width) (hw' : width ≤ 9)
    (hx : 1000 < x) (hmax : x ≤ 100000001)
    (hr : x % 10 ^ width = r) (hc : martinezCube x)
    (hs : SparseCube.incStart SparseCube.roots width r = true) :
    x ∈ SparseCube.roots := by
  have h₁ := SparseCube.screen_true hw hw' hx hr hc
  have h₂ : ¬ 100000001 < r := by have := Nat.mod_le x (10 ^ width); omega
  simp only [SparseCube.screen, Bool.and_eq_true, bne_iff_ne, SparseCube.check_digits] at h₁
  have hmod : x ^ 3 % 10 ^ width = r ^ 3 % 10 ^ width := by
    apply Nat.ModEq.pow 3
    change x % 10 ^ width = r % 10 ^ width
    rw [← hr, Nat.mod_mod]
  let seen := (SparseCube.lowDigits width (r ^ 3)).dedup
  have hn : seen.Nodup := List.nodup_dedup _
  have hseen : seen.toFinset = (SparseCube.lowDigits width (x ^ 3)).toFinset := by
    rw [SparseCube.lowDigits_congr hmod]
    ext d
    simp [seen]
  have hlen : ¬seen.length > 3 := by
    rw [← List.toFinset_card_of_nodup hn, hseen, SparseCube.lowDigits_congr hmod]
    exact Nat.not_lt.mpr h₁.2
  have hcert : SparseCube.incremental SparseCube.roots (9 - width) (10 ^ width) r seen =
      true := by
    simpa only [SparseCube.incStart, h₂, decide_false, beq_iff_eq, h₁.1, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hlen, seen] using hs
  exact SparseCube.incremental_sound hw (by omega) hx hmax hr hc hn hseen hcert

theorem SparseCube.append_incCert (width start left right : Nat)
    (h₁ : SparseCube.incCert width start left = true)
    (h₂ : SparseCube.incCert width (start + left) right = true) :
    SparseCube.incCert width start (left + right) = true := by
  simp only [SparseCube.incCert] at *
  rw [← List.range'_append, List.all_append, h₁]
  simpa using h₂

theorem SparseCube.inc_complete_roots
    (hcert : SparseCube.incCert 5 0 100000 = true)
    (hsmall : (List.range 1001).all (fun r =>
      !(SparseCube.checkRoot r) || SparseCube.roots.contains r) = true)
    {x : Nat} (hx : x ≤ 100000001) (hc : martinezCube x) : x ∈ SparseCube.roots := by
  by_cases h : x ≤ 1000
  · have ht := List.all_eq_true.mp hsmall x (List.mem_range.mpr (by omega))
    have hcheck := (SparseCube.checkRoot_iff hx).mpr hc
    simpa [hcheck] using ht
  · have hmem : x % 10 ^ 5 ∈ List.range' 0 100000 := by
      have hlt := Nat.mod_lt x (show 0 < 10 ^ 5 by decide)
      rw [List.mem_range']
      exact ⟨x % 10 ^ 5, hlt, by simp⟩
    exact SparseCube.incStart_sound (by decide : 1 ≤ 5) (by decide : 5 ≤ 9)
      (by omega) hx rfl hc (List.all_eq_true.mp hcert _ hmem)

theorem SparseCube.small_checked :
    (List.range 1001).all (fun r => !(SparseCube.checkRoot r) ||
      SparseCube.roots.contains r) = true := by
  decide +kernel
