import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hS
    simp only [addLiq, removeLiq, hS, hr0, hr1, ↓reduceIte, Nat.min_self,
      Nat.zero_add]
    by_cases hm : Nat.sqrt (a0 * a1) = 0
    · simp [hm]
    · have hpos : 0 < Nat.sqrt (a0 * a1) := Nat.pos_of_ne_zero hm
      rw [Nat.mul_div_cancel_left a0 hpos, Nat.mul_div_cancel_left a1 hpos]
      exact ⟨Nat.le_refl a0, Nat.le_refl a1⟩
  · generalize hm_def : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have key : ∀ (a r : Nat), m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro a r hle
      by_cases hr : r = 0
      · simp [hr]
      · exact Nat.le_trans (Nat.mul_le_mul_right r hle)
          (Nat.div_mul_le_self _ _)
    have key0 : m * p.r0 ≤ a0 * p.shares := key a0 p.r0 (hm_def ▸ Nat.min_le_left _ _)
    have key1 : m * p.r1 ≤ a1 * p.shares := key a1 p.r1 (hm_def ▸ Nat.min_le_right _ _)
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    simp only [addLiq, removeLiq, hS, ↓reduceIte]
    rw [hm_def, hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm a0 p.shares] at key0
      omega
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm a1 p.shares] at key1
      omega
