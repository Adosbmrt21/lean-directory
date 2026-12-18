import AmmMath.TickMath

open AmmMath.TickMath

namespace Aux036

def factor : Nat → Nat
  | 0 => BIT0_FACTOR
  | 1 => 0xfff97272373d4000
  | 2 => 0xfff2e50f5f657000
  | 3 => 0xffe5caca7e10f000
  | 4 => 0xffcb9843d60f7000
  | 5 => 0xff973b41fa98e800
  | 6 => 0xff2ea16466c9b000
  | 7 => 0xfe5dee046a9a3800
  | 8 => 0xfcbe86c7900bb000
  | 9 => 0xf987a7253ac65800
  | 10 => 0xf3392b0822bb6000
  | 11 => 0xe7159475a2caf000
  | 12 => 0xd097f3bdfd2f2000
  | 13 => 0xa9f746462d9f8000
  | 14 => 0x70d869a156f31c00
  | 15 => 0x31be135f97ed3200
  | 16 => 0x9aa508b5b85a500
  | 17 => 0x5d6af8dedc582c
  | 18 => 0x2216e584f5fa
  | _ => Q64

def factorsFrom : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, s => (0, factor s) :: (factorsFrom n (s + 1)).map (fun p => (p.1 + 1, p.2))

def prodSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else 1) * prodSel a rest

def countSel (a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: rest => (if a.testBit i then 1 else 0) + countSel a rest

def weight : Nat → Nat
  | 0 => 1
  | s + 1 => weight s * factor s

def prodFrom (n s a : Nat) : Nat := prodSel a (factorsFrom n s)
def countFrom (n s a : Nat) : Nat := countSel a (factorsFrom n s)

theorem q64_pos : 0 < Q64 := by decide

theorem factor_bounds (s : Nat) (hs : s ≤ 18) :
    factor s ≤ Q64 ∧ 0 < factor s ∧
      25000 * Q64 ^ s * factor s ≤ 24999 * weight s * Q64 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
      s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨
      s = 16 ∨ s = 17 ∨ s = 18 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prodSel_map_shift (l : List (Nat × Nat)) (a : Nat) :
    prodSel a (l.map (fun p => (p.1 + 1, p.2))) = prodSel (a / 2) l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.map_cons, prodSel]
    rw [ih]
    congr 1
    rw [Nat.testBit_succ]

theorem countSel_map_shift (l : List (Nat × Nat)) (a : Nat) :
    countSel a (l.map (fun p => (p.1 + 1, p.2))) = countSel (a / 2) l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.map_cons, countSel]
    rw [ih]
    congr 1
    rw [Nat.testBit_succ]

theorem prodFrom_succ (n s a : Nat) :
    prodFrom (n + 1) s a =
      (if a.testBit 0 then factor s else 1) * prodFrom n (s + 1) (a / 2) := by
  simp only [prodFrom, factorsFrom, prodSel]
  rw [prodSel_map_shift]

theorem countFrom_succ (n s a : Nat) :
    countFrom (n + 1) s a =
      (if a.testBit 0 then 1 else 0) + countFrom n (s + 1) (a / 2) := by
  simp only [countFrom, factorsFrom, countSel]
  rw [countSel_map_shift]

theorem qbound : ∀ (n s a : Nat), n + s ≤ 19 → a + 1 < 2 ^ n →
    25000 * Q64 ^ s * prodFrom n s (a + 1) * Q64 ^ countFrom n s a ≤
      24999 * weight s * prodFrom n s a * Q64 ^ countFrom n s (a + 1) := by
  intro n
  induction n with
  | zero =>
    intro s a _ ha
    have h : (2 : Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro s a hns ha
    obtain ⟨c, rfl | rfl⟩ : ∃ c, a = 2 * c ∨ a = 2 * c + 1 := by
      refine ⟨a / 2, ?_⟩
      have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have h2 : a = 2 * (a / 2) + a % 2 := by omega
      rcases h1 with h | h <;> omega
    · -- a even: bit s flips 0 -> 1, higher bits unchanged
      have hb0 : (2 * c).testBit 0 = false := by simp [Nat.testBit_zero]
      have hb1 : (2 * c + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have hd0 : (2 * c) / 2 = c := by omega
      have hd1 : (2 * c + 1) / 2 = c := by omega
      simp only [prodFrom_succ, countFrom_succ, hb0, hb1, hd0, hd1,
        Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, Nat.one_mul]
      generalize prodFrom n (s + 1) c = P
      generalize countFrom n (s + 1) c = K
      have hpow : Q64 ^ (1 + K) = Q64 * Q64 ^ K := by
        rw [Nat.pow_add]; simp
      rw [hpow]
      have hf := (factor_bounds s (by omega)).2.2
      calc 25000 * Q64 ^ s * (factor s * P) * Q64 ^ K
          = (25000 * Q64 ^ s * factor s) * (P * Q64 ^ K) := by ac_rfl
        _ ≤ (24999 * weight s * Q64) * (P * Q64 ^ K) :=
            Nat.mul_le_mul_right _ hf
        _ = 24999 * weight s * P * (Q64 * Q64 ^ K) := by ac_rfl
    · -- a odd: bit s flips 1 -> 0, carry into higher bits
      have hb1 : (2 * c + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have hb0 : (2 * c + 1 + 1).testBit 0 = false := by
        have h : 2 * c + 1 + 1 = 2 * (c + 1) := by omega
        rw [h]; simp [Nat.testBit_zero]
      have hd1 : (2 * c + 1) / 2 = c := by omega
      have hd0 : (2 * c + 1 + 1) / 2 = c + 1 := by omega
      have hpow2 : (2 : Nat) ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hc : c + 1 < 2 ^ n := by omega
      have hih := ih (s + 1) c (by omega) hc
      have hw : weight (s + 1) = weight s * factor s := rfl
      rw [hw, Nat.pow_succ] at hih
      simp only [prodFrom_succ, countFrom_succ, hb0, hb1, hd0, hd1,
        Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, Nat.one_mul]
      generalize hP' : prodFrom n (s + 1) (c + 1) = P'
      generalize hP : prodFrom n (s + 1) c = P
      generalize hK : countFrom n (s + 1) c = K
      generalize hK' : countFrom n (s + 1) (c + 1) = K'
      rw [hP', hP, hK, hK'] at hih
      have hpow : Q64 ^ (1 + K) = Q64 * Q64 ^ K := by
        rw [Nat.pow_add]; simp
      calc 25000 * Q64 ^ s * P' * Q64 ^ (1 + K)
          = 25000 * (Q64 ^ s * Q64) * P' * Q64 ^ K := by
            rw [hpow]; ac_rfl
        _ ≤ 24999 * (weight s * factor s) * P * Q64 ^ K' := hih
        _ = 24999 * weight s * (factor s * P) * Q64 ^ K' := by ac_rfl


theorem prodSel_le_pow : ∀ (l : List (Nat × Nat)) (a : Nat),
    (∀ p ∈ l, p.2 ≤ Q64) → prodSel a l ≤ Q64 ^ countSel a l := by
  intro l
  induction l with
  | nil => intro a _; simp [prodSel, countSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro a hl
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hb : a.testBit i
    · simp only [prodSel, countSel, hb, ite_true]
      have hpow : Q64 ^ (1 + countSel a rest) = Q64 * Q64 ^ countSel a rest := by
        rw [Nat.pow_add]; simp
      rw [hpow]
      exact Nat.mul_le_mul hc (ih a hrest)
    · simp only [prodSel, countSel, hb, Bool.false_eq_true, ite_false, Nat.one_mul, Nat.zero_add]
      exact ih a hrest

theorem countSel_le_length : ∀ (l : List (Nat × Nat)) (a : Nat),
    countSel a l ≤ l.length := by
  intro l
  induction l with
  | nil => intro a; simp [countSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro a
    have hih := ih a
    simp only [countSel, List.length_cons]
    by_cases hb : a.testBit i <;> simp [hb] <;> omega

theorem factorsFrom_length : ∀ (n s : Nat), (factorsFrom n s).length = n := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [factorsFrom, List.length_cons, List.length_map, ih]

theorem factorsFrom_bounds : ∀ (n s : Nat), n + s ≤ 19 →
    ∀ p ∈ factorsFrom n s, p.2 ≤ Q64 ∧ 0 < p.2 := by
  intro n
  induction n with
  | zero => intro s _ p hp; simp [factorsFrom] at hp
  | succ n ih =>
    intro s hns p hp
    simp only [factorsFrom, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact ⟨(factor_bounds s (by omega)).1, (factor_bounds s (by omega)).2.1⟩
    · exact ih (s + 1) (by omega) q hq

theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

theorem applyAll_le_applyBits : ∀ (l : List (Nat × Nat)) (a r r' : Nat),
    (∀ p ∈ l, p.2 ≤ Q64) → r' ≤ r → applyAll l r' ≤ applyBits a l r := by
  intro l
  induction l with
  | nil => intro a r r' _ h; exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro a r r' hl h
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih a _ _ hrest
    by_cases hb : a.testBit i
    · simp only [hb, ite_true]
      exact mulShift_mono _ _ _ h
    · simp only [hb, Bool.false_eq_true, ite_false]
      exact Nat.le_trans (mulShift_le_self _ _ hc) h

theorem applyBits_bounds : ∀ (l : List (Nat × Nat)) (a r : Nat),
    (∀ p ∈ l, p.2 ≤ Q64) →
    Q64 ^ countSel a l * applyBits a l r ≤ r * prodSel a l ∧
      r * prodSel a l ≤ Q64 ^ countSel a l * applyBits a l r +
        countSel a l * Q64 ^ countSel a l := by
  intro l
  induction l with
  | nil => intro a r _; simp [applyBits, prodSel, countSel]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    intro a r hl
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases hb : a.testBit i
    · obtain ⟨hih1, hih2⟩ := ih a (mulShift r c) hrest
      have hP := prodSel_le_pow rest a hrest
      have hms1 : Q64 * mulShift r c ≤ r * c := by
        unfold mulShift
        rw [Nat.mul_comm Q64 (r * c / Q64)]
        exact Nat.div_mul_le_self _ _
      have hms2 : r * c ≤ Q64 * mulShift r c + (Q64 - 1) := by
        unfold mulShift
        have hmod : r * c % Q64 < Q64 := Nat.mod_lt _ q64_pos
        have hdm := Nat.div_add_mod (r * c) Q64
        omega
      simp only [applyBits, prodSel, countSel, hb, ite_true]
      generalize hPeq : prodSel a rest = P
      generalize hKeq : countSel a rest = K
      generalize hReq : applyBits a rest (mulShift r c) = R'
      rw [hPeq, hKeq, hReq] at hih1 hih2
      rw [hPeq, hKeq] at hP
      have hpow : Q64 ^ (1 + K) = Q64 * Q64 ^ K := by
        rw [Nat.pow_add]; simp
      rw [hpow]
      constructor
      · calc Q64 * Q64 ^ K * R' = Q64 * (Q64 ^ K * R') := by ac_rfl
          _ ≤ Q64 * (mulShift r c * P) := Nat.mul_le_mul_left _ hih1
          _ = (Q64 * mulShift r c) * P := by ac_rfl
          _ ≤ (r * c) * P := Nat.mul_le_mul_right _ hms1
          _ = r * (c * P) := by ac_rfl
      · calc r * (c * P) = (r * c) * P := by ac_rfl
          _ ≤ (Q64 * mulShift r c + (Q64 - 1)) * P :=
              Nat.mul_le_mul_right _ hms2
          _ = Q64 * (mulShift r c * P) + (Q64 - 1) * P := by
              rw [Nat.add_mul]; congr 1; ac_rfl
          _ ≤ Q64 * (Q64 ^ K * R' + K * Q64 ^ K) + (Q64 - 1) * Q64 ^ K :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hih2)
                (Nat.mul_le_mul_left _ hP)
          _ ≤ Q64 * Q64 ^ K * R' + (1 + K) * (Q64 * Q64 ^ K) := by
              have h1 : Q64 * (Q64 ^ K * R' + K * Q64 ^ K) =
                  Q64 * Q64 ^ K * R' + Q64 * (K * Q64 ^ K) := by
                rw [Nat.mul_add]; congr 1; ac_rfl
              have h2 : (Q64 - 1) * Q64 ^ K + Q64 * (K * Q64 ^ K) ≤
                  (1 + K) * (Q64 * Q64 ^ K) := by
                calc (Q64 - 1) * Q64 ^ K + Q64 * (K * Q64 ^ K)
                    ≤ Q64 * Q64 ^ K + Q64 * (K * Q64 ^ K) :=
                      Nat.add_le_add_right
                        (Nat.mul_le_mul_right _ (Nat.sub_le Q64 1)) _
                  _ = (1 + K) * (Q64 * Q64 ^ K) := by
                      rw [Nat.add_mul, Nat.one_mul]; congr 1; ac_rfl
              rw [h1]; omega
    · have hih := ih a r hrest
      simp only [applyBits, prodSel, countSel, hb, Bool.false_eq_true,
        ite_false, Nat.one_mul, Nat.zero_add]
      exact hih


theorem ratio_eq_applyBits (a : Nat) :
    ratioAtAbsTick a = applyBits a (factorsFrom 19 0) Q64 := by
  have hlist : factorsFrom 19 0 = (0, BIT0_FACTOR) :: FACTORS := by decide
  rw [hlist]
  unfold ratioAtAbsTick
  simp only [applyBits]
  by_cases hb : a.testBit 0
  · have hms : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := by
      unfold mulShift
      exact Nat.mul_div_cancel_left _ q64_pos
    simp [hb, hms]
  · simp [hb]

theorem ratio_low (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  rw [ratio_eq_applyBits]
  have h := applyAll_le_applyBits (factorsFrom 19 0) a Q64 Q64
    (fun p hp => (factorsFrom_bounds 19 0 (by omega) p hp).1)
    (Nat.le_refl Q64)
  have hval : applyAll (factorsFrom 19 0) Q64 = 76162531 := by decide
  rw [hval] at h
  exact h

theorem ratio_high (a : Nat) : ratioAtAbsTick a ≤ Q64 := by
  obtain ⟨hU, -⟩ := applyBits_bounds (factorsFrom 19 0) a Q64
    (fun p hp => (factorsFrom_bounds 19 0 (by omega) p hp).1)
  have hP := prodSel_le_pow (factorsFrom 19 0) a
    (fun p hp => (factorsFrom_bounds 19 0 (by omega) p hp).1)
  have hpos : 0 < Q64 ^ countSel a (factorsFrom 19 0) :=
    Nat.pow_pos q64_pos
  apply Nat.le_of_mul_le_mul_left (c := Q64 ^ countSel a (factorsFrom 19 0))
    _ hpos
  calc Q64 ^ countSel a (factorsFrom 19 0) * ratioAtAbsTick a
      = Q64 ^ countSel a (factorsFrom 19 0) *
          applyBits a (factorsFrom 19 0) Q64 := by rw [ratio_eq_applyBits]
    _ ≤ Q64 * prodSel a (factorsFrom 19 0) := hU
    _ ≤ Q64 * Q64 ^ countSel a (factorsFrom 19 0) :=
        Nat.mul_le_mul_left _ hP
    _ = Q64 ^ countSel a (factorsFrom 19 0) * Q64 := Nat.mul_comm _ _

theorem drop_aux (Q P P' K K' r r' : Nat)
    (hq : 25000 * P' * Q ^ K ≤ 24999 * P * Q ^ K')
    (hU : Q ^ K' * r' ≤ Q * P')
    (hL : Q * P ≤ Q ^ K * (r + K))
    (hK : K ≤ 19) (hQ : 0 < Q) :
    25000 * r' ≤ 24999 * (r + 19) := by
  have hpos : 0 < Q ^ K * Q ^ K' :=
    Nat.mul_pos (Nat.pow_pos hQ) (Nat.pow_pos hQ)
  have hscaled : (Q ^ K * Q ^ K') * (25000 * r') ≤
      (Q ^ K * Q ^ K') * (24999 * (r + K)) := by
    calc (Q ^ K * Q ^ K') * (25000 * r')
        = (25000 * Q ^ K) * (Q ^ K' * r') := by ac_rfl
      _ ≤ (25000 * Q ^ K) * (Q * P') := Nat.mul_le_mul_left _ hU
      _ = Q * (25000 * P' * Q ^ K) := by ac_rfl
      _ ≤ Q * (24999 * P * Q ^ K') := Nat.mul_le_mul_left _ hq
      _ = 24999 * Q ^ K' * (Q * P) := by ac_rfl
      _ ≤ 24999 * Q ^ K' * (Q ^ K * (r + K)) := Nat.mul_le_mul_left _ hL
      _ = (Q ^ K * Q ^ K') * (24999 * (r + K)) := by ac_rfl
  have h := Nat.le_of_mul_le_mul_left hscaled hpos
  have h2 : 24999 * (r + K) ≤ 24999 * (r + 19) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem ratio_drop (a : Nat) (ha : a + 1 < 2 ^ 19) :
    25000 * ratioAtAbsTick (a + 1) ≤ 24999 * (ratioAtAbsTick a + 19) := by
  generalize hl : factorsFrom 19 0 = l
  have hb : ∀ p ∈ l, p.2 ≤ Q64 := by
    rw [← hl]
    exact fun p hp => (factorsFrom_bounds 19 0 (by omega) p hp).1
  have hratio_eq : ∀ x : Nat, ratioAtAbsTick x = applyBits x l Q64 := by
    intro x
    rw [← hl]
    exact ratio_eq_applyBits x
  have hlen : l.length = 19 := by
    rw [← hl]
    exact factorsFrom_length 19 0
  have hq := qbound 19 0 a (by omega) ha
  simp only [prodFrom, countFrom, Nat.pow_zero, Nat.mul_one] at hq
  have hw : weight 0 = 1 := rfl
  rw [hw, Nat.mul_one, hl] at hq
  obtain ⟨hU, -⟩ := applyBits_bounds l (a + 1) Q64 hb
  obtain ⟨-, hL⟩ := applyBits_bounds l a Q64 hb
  have hL2 : Q64 * prodSel a l ≤
      Q64 ^ countSel a l * (ratioAtAbsTick a + countSel a l) := by
    calc Q64 * prodSel a l
        ≤ Q64 ^ countSel a l * applyBits a l Q64 +
          countSel a l * Q64 ^ countSel a l := hL
      _ = Q64 ^ countSel a l * (ratioAtAbsTick a + countSel a l) := by
          rw [hratio_eq, Nat.mul_add,
            Nat.mul_comm (countSel a l) (Q64 ^ countSel a l)]
  have hU2 : Q64 ^ countSel (a + 1) l * ratioAtAbsTick (a + 1) ≤
      Q64 * prodSel (a + 1) l := by
    rw [← hratio_eq] at hU
    exact hU
  have hK : countSel a l ≤ 19 := by
    have h1 := countSel_le_length l a
    omega
  generalize hP' : prodSel (a + 1) l = P'
  generalize hP : prodSel a l = P
  generalize hK' : countSel (a + 1) l = K'
  generalize hKeq : countSel a l = K
  generalize hr' : ratioAtAbsTick (a + 1) = r'
  generalize hr : ratioAtAbsTick a = r
  rw [hP', hP, hK', hKeq] at hq
  rw [hP', hK', hr'] at hU2
  rw [hP, hKeq, hr] at hL2
  rw [hKeq] at hK
  exact drop_aux Q64 P P' K K' r r' hq hU2 hL2 hK q64_pos

theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have ha19 : a + 1 < 2 ^ 19 := by
    have h : (2 : Nat) ^ 19 = 524288 := by decide
    omega
  have hdrop := ratio_drop a ha19
  have hlow := ratio_low a
  omega

theorem inv_aux (M Q r r' d : Nat) (hMQ : 4000000 * Q ≤ M)
    (hd : d * r ≤ M) (hlow : 76162531 ≤ r) (hhigh : r' ≤ Q)
    (hdrop : 25000 * r' ≤ 24999 * r + 474981) :
    (d + 1) * r' ≤ M := by
  have h1 : 25000 * (d * r') ≤ 24999 * (d * r) + 474981 * d := by
    have h := Nat.mul_le_mul_left d hdrop
    calc 25000 * (d * r') = d * (25000 * r') := by ac_rfl
      _ ≤ d * (24999 * r + 474981) := h
      _ = 24999 * (d * r) + 474981 * d := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
  have h2 : 160 * (474981 * d) ≤ M := by
    calc 160 * (474981 * d) = (474981 * 160) * d := by ac_rfl
      _ ≤ 76162531 * d := Nat.mul_le_mul_right d (by decide)
      _ = d * 76162531 := by ac_rfl
      _ ≤ d * r := Nat.mul_le_mul_left d hlow
      _ ≤ M := hd
  have h3 : 160 * (25000 * r') ≤ M := by
    calc 160 * (25000 * r') = 4000000 * r' := by ac_rfl
      _ ≤ 4000000 * Q := Nat.mul_le_mul_left _ hhigh
      _ ≤ M := hMQ
  have h4 : 160 * (24999 * (d * r)) ≤ 160 * 24999 * M := by
    calc 160 * (24999 * (d * r)) = (160 * 24999) * (d * r) := by ac_rfl
      _ ≤ (160 * 24999) * M := Nat.mul_le_mul_left _ hd
      _ = 160 * 24999 * M := by ac_rfl
  have hscaled : 4000000 * ((d + 1) * r') ≤ 4000000 * M := by
    have hexp : 4000000 * ((d + 1) * r') =
        160 * (25000 * (d * r')) + 160 * (25000 * r') := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [hexp]
    have h1' : 160 * (25000 * (d * r')) ≤ 160 * 24999 * M + M := by
      calc 160 * (25000 * (d * r'))
          ≤ 160 * (24999 * (d * r) + 474981 * d) :=
            Nat.mul_le_mul_left _ h1
        _ = 160 * (24999 * (d * r)) + 160 * (474981 * d) := Nat.mul_add ..
        _ ≤ 160 * 24999 * M + M := Nat.add_le_add h4 h2
    have hcoeff : 160 * 24999 = 3999840 := rfl
    omega
  exact Nat.le_of_mul_le_mul_left hscaled (by decide)

theorem q64_mul_le_u128 : 4000000 * Q64 ≤ U128_MAX := by decide

theorem inv_step (a : Nat) (ha : a < 443636) :
    U128_MAX / ratioAtAbsTick a < U128_MAX / ratioAtAbsTick (a + 1) := by
  have ha19 : a + 1 < 2 ^ 19 := by
    have h : (2 : Nat) ^ 19 = 524288 := by decide
    omega
  have hdrop0 := ratio_drop a ha19
  have e : 24999 * (ratioAtAbsTick a + 19) =
      24999 * ratioAtAbsTick a + 474981 := by
    rw [Nat.mul_add]
  rw [e] at hdrop0
  have hpos : 0 < ratioAtAbsTick (a + 1) :=
    Nat.lt_of_lt_of_le (by decide) (ratio_low (a + 1))
  have hle : U128_MAX / ratioAtAbsTick a + 1 ≤
      U128_MAX / ratioAtAbsTick (a + 1) := by
    rw [Nat.le_div_iff_mul_le hpos]
    exact inv_aux U128_MAX Q64 (ratioAtAbsTick a) (ratioAtAbsTick (a + 1))
      (U128_MAX / ratioAtAbsTick a) q64_mul_le_u128
      (Nat.div_mul_le_self _ _) (ratio_low a) (ratio_high (a + 1)) hdrop0
  exact hle

theorem ratio_strict_of_lt {a b : Nat} (h : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have key : ∀ d a : Nat, 0 < d → a + d ≤ 443636 →
      ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
    intro d
    induction d with
    | zero => intro a hd _; omega
    | succ d ih =>
      intro a hd had
      by_cases hd0 : d = 0
      · subst hd0
        have e : a + (0 + 1) = a + 1 := by omega
        rw [e]
        exact ratio_step a (by omega)
      · have h1 : ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick (a + d) := by
          have e : a + (d + 1) = (a + d) + 1 := by omega
          rw [e]
          exact ratio_step (a + d) (by omega)
        have h2 := ih a (by omega) (by omega)
        exact Nat.lt_trans h1 h2
  have h2 := key (b - a) a (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (by omega : a ≤ b)] at h2

theorem inv_strict_of_lt {a b : Nat} (h : a < b) (hb : b ≤ 443636) :
    U128_MAX / ratioAtAbsTick a < U128_MAX / ratioAtAbsTick b := by
  have key : ∀ d a : Nat, 0 < d → a + d ≤ 443636 →
      U128_MAX / ratioAtAbsTick a < U128_MAX / ratioAtAbsTick (a + d) := by
    intro d
    induction d with
    | zero => intro a hd _; omega
    | succ d ih =>
      intro a hd had
      by_cases hd0 : d = 0
      · subst hd0
        have e : a + (0 + 1) = a + 1 := by omega
        rw [e]
        exact inv_step a (by omega)
      · have h1 : U128_MAX / ratioAtAbsTick (a + d) <
            U128_MAX / ratioAtAbsTick (a + (d + 1)) := by
          have e : a + (d + 1) = (a + d) + 1 := by omega
          rw [e]
          exact inv_step (a + d) (by omega)
        have h2 := ih a (by omega) (by omega)
        exact Nat.lt_trans h2 h1
  have h2 := key (b - a) a (by omega) (by omega)
  rwa [Nat.add_sub_cancel' (by omega : a ≤ b)] at h2

theorem ratio_zero : ratioAtAbsTick 0 = Q64 := by decide

theorem price_pos_gt (t : Int) (ht : 0 < t) (hhi : t ≤ 443636) :
    Q64 < sqrtPriceAtTick t := by
  have ha1 : 1 ≤ t.natAbs := by omega
  have ha2 : t.natAbs ≤ 443636 := by omega
  have hratio_lt : ratioAtAbsTick t.natAbs < Q64 := by
    have h := ratio_strict_of_lt (a := 0) (b := t.natAbs) (by omega) ha2
    rwa [ratio_zero] at h
  have hratio_pos : 0 < ratioAtAbsTick t.natAbs := by
    have h := ratio_low t.natAbs; omega
  unfold sqrtPriceAtTick
  rw [ite_eq_left ht, Nat.lt_div_iff_mul_lt hratio_pos]
  have hQQ : Q64 * Q64 = U128_MAX + 1 := by decide
  have hle : Q64 * ratioAtAbsTick t.natAbs ≤ Q64 * (Q64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexp : Q64 * (Q64 - 1) = Q64 * Q64 - Q64 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hlow := ratio_low t.natAbs
  have hle2 : Q64 * ratioAtAbsTick t.natAbs ≤ U128_MAX + 1 - Q64 :=
    Nat.le_trans hle (by rw [hexp, hQQ]; exact Nat.le_refl _)
  have hQU : Q64 ≤ U128_MAX := by decide
  omega

theorem price_nonpos_le (t : Int) (ht : t ≤ 0) :
    sqrtPriceAtTick t ≤ Q64 := by
  unfold sqrtPriceAtTick
  rw [ite_eq_right (by omega)]
  exact ratio_high t.natAbs


end Aux036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  simp only [MIN_TICK, MAX_TICK] at hlo hhi
  by_cases ht' : t' ≤ 0
  · have habs : t'.natAbs < t.natAbs := by omega
    have hb : t.natAbs ≤ 443636 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact Aux036.ratio_strict_of_lt habs hb
  · by_cases ht : t ≤ 0
    · calc sqrtPriceAtTick t ≤ Q64 := Aux036.price_nonpos_le t ht
        _ < sqrtPriceAtTick t' := Aux036.price_pos_gt t' (by omega) (by omega)
    · unfold sqrtPriceAtTick
      rw [ite_eq_left (by omega : 0 < t), ite_eq_left (by omega : 0 < t')]
      exact Aux036.inv_strict_of_lt (by omega) (by omega)
