/-
  BackelinOneto.lean
  Pure-Init Lean 4.36.0 formalization of the universal arithmetic, multicyclic weight,
  binomial, telescoping-cancellation, and socle/levelness/Gorenstein dichotomy theorems
  underlying the resolution of the Backelin-Oneto (JPAA 2015) power-ideal conjectures.

  Author: Lluis Eriksson
  Axioms allowed: at most {propext, Quot.sound} (zero sorry, zero admit, zero native_decide).
-/

namespace BackelinOneto

/-- Standard binomial coefficient C(n, r). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => choose n r + choose n (r + 1)

/-- Standard factorial n!. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Sum of coordinates (weight) of a multicyclic vector represented in {0, ..., k - 1}. -/
def weight : List Nat → Nat
  | [] => 0
  | x :: xs => x + weight xs

/-- Coordinatewise difference modulo k on lists of canonical representatives in {0, ..., k - 1}. -/
def modDiff (k : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => ((x + k - y) % k) :: modDiff k xs ys

/-- Exact socle degree spread t_max(k, n, d) = min(d, ((k - 2)(n + 1) + 1) / (k - 1)). -/
def tMax (k n d : Nat) : Nat :=
  Nat.min d (((k - 2) * (n + 1) + 1) / (k - 1))

/-- Sum of C(n - 1 + r, n - 1) for r = 0, ..., j. -/
def hockeySum (n : Nat) : Nat → Nat
  | 0 => choose (n - 1) (n - 1)
  | j + 1 => hockeySum n j + choose (n - 1 + (j + 1)) (n - 1)

/-- Denominator fact(a - l) * fact(c + l + 1) in the Case C2 telescoping antiderivative. -/
def teleDen (a c l : Nat) : Nat :=
  fact (a - l) * fact (c + l + 1)

-- Helper arithmetic lemmas (pure Init, constructive)

private theorem mul_pred_add (k x : Nat) (hk : 1 ≤ k) : k * x = (k - 1) * x + x := by
  have hk1 : k = (k - 1) + 1 := by omega
  calc k * x = ((k - 1) + 1) * x := by rw [← hk1]
    _ = (k - 1) * x + 1 * x := Nat.add_mul (k - 1) 1 x
    _ = (k - 1) * x + x := by rw [Nat.one_mul]

private theorem nat_mul_eq_one (a b : Nat) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact absurd h (by decide)
  | succ a' =>
      cases b with
      | zero => rw [Nat.mul_zero] at h; exact absurd h (by decide)
      | succ b' =>
          cases a' with
          | zero =>
              rw [Nat.one_mul] at h
              exact ⟨rfl, h⟩
          | succ a'' =>
              have hge : 2 * 1 ≤ (a'' + 2) * (b' + 1) :=
                Nat.mul_le_mul (Nat.le_add_left 2 a'') (Nat.succ_le_succ (Nat.zero_le b'))
              rw [h] at hge
              exact absurd hge (by decide)

-- ============================================================================
-- Section 1: Binomial and Hockey-Stick Theorems
-- ============================================================================

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ m r : Nat, m < r → choose m r = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => absurd h (by omega)
  | m + 1, r + 1, h => by
      simp only [choose]
      rw [choose_eq_zero_of_lt m r (by omega), choose_eq_zero_of_lt m (r + 1) (by omega)]

theorem choose_diag : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [choose, choose_diag n, choose_eq_zero_of_lt n (n + 1) (by omega)]

theorem choose_pos : ∀ m r : Nat, r ≤ m → 1 ≤ choose m r
  | m, 0, _ => by rw [choose_zero_right]; exact Nat.le_refl 1
  | 0, r + 1, h => absurd h (by omega)
  | m + 1, r + 1, h => by
      simp only [choose]
      have h1 := choose_pos m r (by omega)
      omega

theorem choose_mono_left (a b r : Nat) (hab : a ≤ b) : choose a r ≤ choose b r := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      cases r with
      | zero => simp only [choose_zero_right]; exact Nat.le_refl 1
      | succ r' =>
          simp only [choose]
          omega

theorem choose_strict_mono_left (n j q : Nat) (hn : 1 ≤ n) (hjq : j < q) :
    choose (n + j) n < choose (n + q) n := by
  have hstep : ∀ t : Nat, choose (n + t) n < choose (n + (t + 1)) n := by
    intro t
    have heq : n + (t + 1) = (n + t) + 1 := by omega
    rw [heq]
    cases n with
    | zero => omega
    | succ n' =>
        simp only [choose]
        have hp : 1 ≤ choose (n' + 1 + t) n' := choose_pos (n' + 1 + t) n' (by omega)
        omega
  have h1 : choose (n + j) n < choose (n + (j + 1)) n := hstep j
  have h2 : choose (n + (j + 1)) n ≤ choose (n + q) n :=
    choose_mono_left (n + (j + 1)) (n + q) n (by omega)
  omega

theorem hockey_stick_sum (n j : Nat) (hn : 1 ≤ n) :
    hockeySum n j = choose (n + j) n := by
  induction j with
  | zero =>
      simp only [hockeySum, Nat.add_zero]
      rw [choose_diag (n - 1), choose_diag n]
  | succ j' ih =>
      simp only [hockeySum, ih]
      cases n with
      | zero => omega
      | succ n' =>
          have h1 : n' + 1 - 1 + (j' + 1) = n' + j' + 1 := by omega
          have h2 : n' + 1 - 1 = n' := by omega
          have h3 : n' + 1 + (j' + 1) = (n' + j' + 1) + 1 := by omega
          have h4 : n' + 1 + j' = n' + j' + 1 := by omega
          rw [h1, h2, h3, h4]
          simp only [choose]
          omega

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      simp only [choose, choose_zero_right, choose_one_right n]
      omega

theorem choose_pred_eq : ∀ n : Nat, 1 ≤ n → choose n (n - 1) = n
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
      have hs1 : n + 2 - 1 = n + 1 := by omega
      rw [hs1]
      simp only [choose]
      rw [choose_diag n, choose_eq_zero_of_lt n (n + 1) (by omega)]
      have ih := choose_pred_eq (n + 1) (by omega)
      have hs2 : n + 1 - 1 = n := by omega
      rw [hs2] at ih
      omega

theorem choose_eq_one_of_le (m r : Nat) (hrm : r ≤ m) (h1 : choose m r = 1) :
    r = 0 ∨ r = m := by
  if hr0 : r = 0 then
    exact Or.inl hr0
  else if hrm_eq : r = m then
    exact Or.inr hrm_eq
  else
    exfalso
    have hmono : choose (r + 1) r ≤ choose m r := choose_mono_left (r + 1) m r (by omega)
    have hval : choose (r + 1) r = r + 1 := by
      have h := choose_pred_eq (r + 1) (by omega)
      have hs : r + 1 - 1 = r := by omega
      rw [hs] at h
      exact h
    omega

-- ============================================================================
-- Section 2: Multicyclic Weight Non-Negativity & Threshold Theorems (Conj 2 & 3)
-- ============================================================================

theorem coord_mod_diff_bound (k h a : Nat) (hk : 2 ≤ k) (hh : h < k) (ha : a < k) :
    (h + k - a) % k ≤ h + (k - 1) * a := by
  if ha0 : a = 0 then
    subst ha0
    have hmod : (h + k - 0) % k = h := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hh]
    rw [hmod]
    omega
  else
    have ha1 : 1 ≤ a := by omega
    if hle : a ≤ h then
      have hmod : (h + k - a) % k = h - a := by
        have heq : h + k - a = (h - a) + k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    else
      have hlt : h + k - a < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hmul : k - 1 ≤ (k - 1) * a := Nat.le_mul_of_pos_right (k - 1) ha1
      omega

theorem weight_mod_diff_bound (k : Nat) (hk : 2 ≤ k) :
    ∀ (h a : List Nat),
      (∀ x ∈ h, x < k) → (∀ y ∈ a, y < k) →
      weight (modDiff k h a) ≤ weight h + (k - 1) * weight a
  | [], _, _, _ => by simp only [modDiff, weight]; omega
  | _ :: _, [], _, _ => by simp only [modDiff, weight]; omega
  | x :: xs, y :: ys, hh, ha => by
      simp only [modDiff, weight]
      have hx : x < k := hh x (List.Mem.head _)
      have hy : y < k := ha y (List.Mem.head _)
      have hxs : ∀ u ∈ xs, u < k := fun u hu => hh u (List.Mem.tail _ hu)
      have hys : ∀ v ∈ ys, v < k := fun v hv => ha v (List.Mem.tail _ hv)
      have hcoord := coord_mod_diff_bound k x y hk hx hy
      have ih := weight_mod_diff_bound k hk xs ys hxs hys
      rw [Nat.mul_add]
      omega

theorem multicyclic_summand_nonneg (k d j : Nat) (hk : 2 ≤ k) (hjd : j ≤ d)
    (h a : List Nat) (hh : ∀ x ∈ h, x < k) (ha : ∀ y ∈ a, y < k)
    (hwh : weight h ≤ (k - 1) * (d - j)) (hwa : weight a ≤ j) :
    weight (modDiff k h a) ≤ (k - 1) * d := by
  have h1 := weight_mod_diff_bound k hk h a hh ha
  have h2 : (k - 1) * weight a ≤ (k - 1) * j := Nat.mul_le_mul_left (k - 1) hwa
  have h3 : (k - 1) * (d - j) + (k - 1) * j = (k - 1) * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjd]
  omega

theorem threshold_gt_iff (k d j w q : Nat) (hk : 2 ≤ k) (hjd : j ≤ d)
    (hrel : (k - 1) * d + j = w + k * q) :
    j < q ↔ w < (k - 1) * (d - j) := by
  have hdiff : (k - 1) * d = (k - 1) * (d - j) + (k - 1) * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjd]
  have hkj : k * j = (k - 1) * j + j := mul_pred_add k j (by omega)
  constructor
  · intro hlt
    have hkq : k * j + k ≤ k * q := by
      calc k * j + k = k * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ k * q := Nat.mul_le_mul_left k hlt
    omega
  · intro hw
    if hqle : q ≤ j then
      have hkq : k * q ≤ k * j := Nat.mul_le_mul_left k hqle
      omega
    else
      omega

theorem threshold_eq_iff (k d j w q : Nat) (hk : 2 ≤ k) (hjd : j ≤ d)
    (hrel : (k - 1) * d + j = w + k * q) :
    q = j ↔ w = (k - 1) * (d - j) := by
  have hdiff : (k - 1) * d = (k - 1) * (d - j) + (k - 1) * j := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjd]
  have hkj : k * j = (k - 1) * j + j := mul_pred_add k j (by omega)
  constructor
  · intro hq
    subst hq
    omega
  · intro hw
    have hkq : k * q = k * j := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hkq

theorem threshold_lt_iff (k d j w q : Nat) (hk : 2 ≤ k) (hjd : j ≤ d)
    (hrel : (k - 1) * d + j = w + k * q) :
    q < j ↔ (k - 1) * (d - j) < w := by
  have hgt := threshold_gt_iff k d j w q hk hjd hrel
  have heq := threshold_eq_iff k d j w q hk hjd hrel
  constructor
  · intro hq
    if hw : (k - 1) * (d - j) < w then exact hw
    else if hweq : w = (k - 1) * (d - j) then
      have := heq.mpr hweq; omega
    else
      have := hgt.mpr (by omega); omega
  · intro hw
    if hq : q < j then exact hq
    else if hqeq : q = j then
      have := heq.mp hqeq; omega
    else
      have := hgt.mp (by omega); omega

theorem vanishing_above_top (k d j w q : Nat) (hk : 2 ≤ k) (hd : 1 ≤ d) (hj : d - 1 ≤ j)
    (hrel : (k - 1) * d + j = w + k * q) :
    q ≤ j := by
  if hqle : q ≤ j then
    exact hqle
  else
    exfalso
    have hq : j + 1 ≤ q := by omega
    have hkq : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hq
    have hmul_j : (k - 1) * d ≤ (k - 1) * (j + 1) := Nat.mul_le_mul_left (k - 1) (by omega)
    have hkj1 : k * (j + 1) = (k - 1) * (j + 1) + (j + 1) := mul_pred_add k (j + 1) (by omega)
    omega

-- ============================================================================
-- Section 3: Socle Parameterization, Telescoping Identity, Levelness & Gorenstein
-- ============================================================================

theorem socle_degree_param_iff (k d m w : Nat) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hm : (k - 1) * d - 1 ≤ m) (hwm : w ≤ m) :
    m - w = k * (m - ((k - 1) * d - 1)) ↔
      ∃ t : Nat, 1 ≤ t ∧ t ≤ d ∧ m + t = k * d - 1 ∧ w + 1 = (k - 1) * t := by
  have hkd : k * d = (k - 1) * d + d := mul_pred_add k d (by omega)
  have hD : 1 ≤ (k - 1) * d := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (k - 1) * d := Nat.mul_le_mul (by omega) hd
  constructor
  · intro heq
    let q := m - ((k - 1) * d - 1)
    have hq_def : q = m - ((k - 1) * d - 1) := rfl
    have heq' : m - w = k * q := by rw [hq_def]; exact heq
    have hkq_exp : k * q = (k - 1) * q + q := mul_pred_add k q (by omega)
    have hqd : q ≤ d - 1 := by
      if hle : q ≤ d - 1 then
        exact hle
      else
        have hqd1 : d ≤ q := by omega
        have hmul : (k - 1) * d ≤ (k - 1) * q := Nat.mul_le_mul_left (k - 1) hqd1
        omega
    refine ⟨d - q, by omega, by omega, by omega, ?_⟩
    have hmul_dq : (k - 1) * (d - q) + (k - 1) * q = (k - 1) * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hkq : k * q = (k - 1) * q + q := mul_pred_add k q (by omega)
    omega
  · rintro ⟨t, ht1, htd, hmt, hwt⟩
    let q := d - t
    have hq_def : q = d - t := rfl
    have hmq : m - ((k - 1) * d - 1) = q := by omega
    rw [hmq]
    have hmul_qt : (k - 1) * q + (k - 1) * t = (k - 1) * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel htd]
    have hkq : k * q = (k - 1) * q + q := mul_pred_add k q (by omega)
    omega

private theorem div_ge_two_mp (a b : Nat) (h : 2 ≤ a / b) : 2 * b ≤ a := by
  have h1 : b * 2 ≤ b * (a / b) := Nat.mul_le_mul_left b h
  have h2 : b * (a / b) ≤ a := Nat.mul_div_le a b
  rw [Nat.mul_comm] at h1
  exact Nat.le_trans h1 h2

private theorem div_ge_two_mpr (a b : Nat) (hb : 0 < b) (h : 2 * b ≤ a) : 2 ≤ a / b := by
  have h1 : (2 * b) / b ≤ a / b := Nat.div_le_div_right h
  rw [Nat.mul_div_cancel 2 hb] at h1
  exact h1

theorem tMax_ge_two_iff (k n d : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) (_hd : 1 ≤ d) :
    2 ≤ tMax k n d ↔ 3 ≤ k ∧ 2 ≤ n ∧ 2 ≤ d := by
  unfold tMax
  constructor
  · intro h
    have hd2 : 2 ≤ d := Nat.le_trans h (Nat.min_le_left _ _)
    have hq2 : 2 ≤ ((k - 2) * (n + 1) + 1) / (k - 1) := Nat.le_trans h (Nat.min_le_right _ _)
    have hlin : 2 * (k - 1) ≤ (k - 2) * (n + 1) + 1 := div_ge_two_mp _ _ hq2
    have hk3 : 3 ≤ k := by
      if h3 : 3 ≤ k then exact h3
      else
        have hk2 : k = 2 := by omega
        subst hk2
        have hzero : (2 - 2) * (n + 1) = 0 := by rw [Nat.sub_self, Nat.zero_mul]
        omega
    have hn2 : 2 ≤ n := by
      if h2 : 2 ≤ n then exact h2
      else
        have hn1 : n = 1 := by omega
        subst hn1
        omega
    exact ⟨hk3, hn2, hd2⟩
  · rintro ⟨hk3, hn2, hd2⟩
    apply Nat.le_min.mpr
    refine ⟨hd2, div_ge_two_mpr _ _ (by omega) ?_⟩
    have hmul : (k - 2) * 3 ≤ (k - 2) * (n + 1) := Nat.mul_le_mul_left (k - 2) (by omega)
    omega

theorem tMax_pos (k n d : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 ≤ tMax k n d := by
  unfold tMax
  apply Nat.le_min.mpr
  refine ⟨hd, ?_⟩
  have hk1_pos : 0 < k - 1 := by omega
  have hle : k - 1 ≤ (k - 2) * (n + 1) + 1 := by
    have hmul : (k - 2) * 2 ≤ (k - 2) * (n + 1) := Nat.mul_le_mul_left (k - 2) (by omega)
    omega
  have := Nat.div_le_div_right (c := k - 1) hle
  rw [Nat.div_self hk1_pos] at this
  exact this

theorem tMax_eq_one_iff (k n d : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    tMax k n d = 1 ↔ k = 2 ∨ n = 1 ∨ d = 1 := by
  have hpos := tMax_pos k n d hk hn hd
  have hge2 := tMax_ge_two_iff k n d hk hn hd
  constructor
  · intro h1
    if hk2 : k = 2 then exact Or.inl hk2
    else if hn1 : n = 1 then exact Or.inr (Or.inl hn1)
    else if hd1 : d = 1 then exact Or.inr (Or.inr hd1)
    else
      have h2 := hge2.mpr ⟨by omega, by omega, by omega⟩
      omega
  · intro hor
    if h1 : tMax k n d = 1 then exact h1
    else
      have ⟨hk3, hn2, hd2⟩ := hge2.mp (by omega)
      rcases hor with rfl | rfl | rfl <;> omega

theorem gorenstein_dichotomy_iff (k n d : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (tMax k n d = 1 ∧ choose (n + k - 2) n * choose (n + d - 2) (n - 1) = 1) ↔
      (k = 2 ∧ (n = 1 ∨ d = 1)) := by
  constructor
  · rintro ⟨_, hprod⟩
    rcases nat_mul_eq_one _ _ hprod with ⟨hc1, hc2⟩
    clear hprod
    have hk_eq : k = 2 := by
      rcases choose_eq_one_of_le (n + k - 2) n (by omega) hc1 with h0 | heq <;> omega
    have hnd : n = 1 ∨ d = 1 := by
      rcases choose_eq_one_of_le (n + d - 2) (n - 1) (by omega) hc2 with h0 | heq
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact ⟨hk_eq, hnd⟩
  · rintro ⟨hk2, hnd⟩
    subst hk2
    refine ⟨(tMax_eq_one_iff 2 n d (Nat.le_refl 2) hn hd).mpr (Or.inl rfl), ?_⟩
    have h1 : choose (n + 2 - 2) n = 1 := by
      rw [Nat.add_sub_cancel, choose_diag n]
    rw [h1, Nat.one_mul]
    rcases hnd with hn1 | hd1
    · subst hn1
      simp only [Nat.sub_self, choose_zero_right]
    · subst hd1
      have heq : n + 1 - 2 = n - 1 := by omega
      rw [heq, choose_diag (n - 1)]

/-- Exact factorial cross-cancellation for the Case C2 telescoping antiderivative D_0(Q). -/
theorem telescoping_cross_cancel (a c l : Nat) (hl : l < a) :
    (a - l) * teleDen a c (l + 1) = (c + l + 2) * teleDen a c l := by
  unfold teleDen
  have ha : a - l = (a - (l + 1)) + 1 := by omega
  have hc : c + (l + 1) + 1 = (c + l + 1) + 1 := by omega
  have hc2 : c + l + 2 = (c + l + 1) + 1 := by omega
  rw [ha, hc, hc2]
  simp only [fact]
  ac_rfl

/-- Base term (l = 0) of the Case C2 telescoping antiderivative: (c + 1) * a! * c! = teleDen(a, c, 0). -/
theorem telescoping_base_term (a c : Nat) :
    (c + 1) * (fact a * fact c) = teleDen a c 0 := by
  unfold teleDen
  have h0 : a - 0 = a := by omega
  have h1 : c + 0 + 1 = c + 1 := by omega
  rw [h0, h1]
  simp only [fact]
  ac_rfl

end BackelinOneto
