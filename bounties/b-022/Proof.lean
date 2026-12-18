import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Arithmetic facts. Offsets: owner 40, lamports 72, data_len 80, data 88.
  have htNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have e48 : ((40 + 8 : UInt64)).toNat = 48 := rfl
  have e56 : ((40 + 16 : UInt64)).toNat = 56 := rfl
  have e64 : ((40 + 24 : UInt64)).toNat = 64 := rfl
  have hT : ∀ c : UInt64, c.toNat ≤ 96 →
      (target + c).toNat = target.toNat + c.toNat ∧
      target + c ≤ 0xFFFFFFFFFFFFFFF7 := by
    intro c hc
    have hsum : target.toNat + c.toNat < 2 ^ 64 := by omega
    refine ⟨?_, UInt64.le_iff_toNat_le.mpr ?_⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
      have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
  -- A target word at offset `c` (40 ≤ c ≤ 88) is disjoint from the
  -- recipient lamport word.
  have hdisjR : ∀ c : UInt64, 40 ≤ c.toNat → c.toNat ≤ 88 →
      (target + c) + 8 ≤ recipient + ABI.accLamportsOffset ∨
      (recipient + ABI.accLamportsOffset) + 8 ≤ target + c := by
    intro c hc1 hc2
    have hR : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
      have h1 := UInt64.le_iff_toNat_le.mp hrec
      have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    have hR8 : ((recipient + ABI.accLamportsOffset) + 8).toNat =
        (recipient + ABI.accLamportsOffset).toNat + 8 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rfl
    have ha8 : ((target + c) + 8).toNat = target.toNat + c.toNat + 8 := by
      rw [UInt64.toNat_add, (hT c (by omega)).1,
        Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rfl
    rcases hdisj with hd | hd
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [hR8, (hT c (by omega)).1]
      have hd' := UInt64.le_iff_toNat_le.mp hd
      rw [hR8, (hT 40 (by decide)).1] at hd'
      omega
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [ha8]
      have hd' := UInt64.le_iff_toNat_le.mp hd
      have h88 : ((target + ABI.accDataOffset) + 8).toNat = target.toNat + 88 + 8 := by
        rw [UInt64.toNat_add, (hT 88 (by decide)).1,
          Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
        rfl
      rw [h88] at hd'
      omega
  -- Two target words at disjoint offsets are disjoint.
  have hdisjT : ∀ c d : UInt64, c.toNat ≤ 88 → d.toNat ≤ 88 →
      (c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) →
      (target + c) + 8 ≤ target + d ∨ (target + d) + 8 ≤ target + c := by
    intro c d hc hd hcd
    have hc8 : ((target + c) + 8).toNat = target.toNat + c.toNat + 8 := by
      rw [UInt64.toNat_add, (hT c (by omega)).1,
        Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rfl
    have hd8 : ((target + d) + 8).toNat = target.toNat + d.toNat + 8 := by
      rw [UInt64.toNat_add, (hT d (by omega)).1,
        Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rfl
    rcases hcd with h1 | h1
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [hc8, (hT d (by omega)).1]; omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [hd8, (hT c (by omega)).1]; omega
  -- Peel the checks, as in `close_requires_writable_and_no_overflow`.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hspec.2.2.2, hspec.2.1] at h
            -- Remaining: the eight stores (one conditional).
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind] at h
            -- `h` is now `.ok () (nested writes) = .ok () s'`.
            have hs' : s' = ((((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64 (recipient + ABI.accLamportsOffset)
                      (s.readU64 (recipient + ABI.accLamportsOffset) +
                        s.readU64 (target + ABI.accLamportsOffset))).writeU64 (target + ABI.accDataOffset) 0).writeU64 (target + ABI.accDataLenOffset) 0).writeU64 (target + ABI.accOwnerOffset) 0).writeU64 (target + ABI.accOwnerOffset + 8) 0).writeU64 (target + ABI.accOwnerOffset + 16) 0).writeU64 (target + ABI.accOwnerOffset + 24) 0) ∨
                s' = (((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64 (recipient + ABI.accLamportsOffset)
                      (s.readU64 (recipient + ABI.accLamportsOffset) +
                        s.readU64 (target + ABI.accLamportsOffset))).writeU64 (target + ABI.accDataLenOffset) 0).writeU64 (target + ABI.accOwnerOffset) 0).writeU64 (target + ABI.accOwnerOffset + 8) 0).writeU64 (target + ABI.accOwnerOffset + 16) 0).writeU64 (target + ABI.accOwnerOffset + 24) 0) := by
              by_cases hd : (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset)
                    (s.readU64 (recipient + ABI.accLamportsOffset) +
                      s.readU64 (target + ABI.accLamportsOffset)))).readU64
                    (target + ABI.accDataLenOffset) ≥ 8
              · simp only [hd, ↓reduceIte] at h
                dsimp only [SolanaM.bind] at h
                exact Or.inl (by cases h; rfl)
              · simp only [hd, ↓reduceIte] at h
                dsimp only [SolanaM.bind] at h
                exact Or.inr (by cases h; rfl)
            -- Read-over-write helpers, specialized.
            have hRd : ∀ (t : SvmState) (c : UInt64) (v : UInt64),
                40 ≤ c.toNat → c.toNat ≤ 88 →
                (t.writeU64 (target + c) v).readU64
                    (recipient + ABI.accLamportsOffset) =
                  t.readU64 (recipient + ABI.accLamportsOffset) := by
              intro t c v hc1 hc2
              exact SvmState.readU64_writeU64_disjoint t (target + c)
                (recipient + ABI.accLamportsOffset) v (hdisjR c hc1 hc2)
                (hT c (by omega)).2 hrec
            have hTd : ∀ (t : SvmState) (c d : UInt64) (v : UInt64),
                c.toNat ≤ 88 → d.toNat ≤ 88 →
                (c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) →
                (t.writeU64 (target + c) v).readU64 (target + d) =
                  t.readU64 (target + d) := by
              intro t c d v hc hd hcd
              exact SvmState.readU64_writeU64_disjoint t (target + c) (target + d) v
                (hdisjT c d hc hd hcd) (hT c (by omega)).2 (hT d (by omega)).2
            -- Owner-word write addresses are `target + 40 + j`; rewrite as
            -- `target + (40 + j)` where needed.
            have hAssoc : ∀ j : UInt64, target + ABI.accOwnerOffset + j =
                target + (40 + j) := by
              intro j
              apply UInt64.toBitVec_inj.mp
              exact BitVec.add_assoc target.toBitVec _ _
            rcases hs' with hs' | hs' <;> rw [hs']
            · refine ⟨?_, ?_, ?_, ?_⟩
              · -- target lamports
                rw [hAssoc 24, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 16, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 8, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 40 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 80 72 _ (by decide) (by decide) (Or.inr (by decide)),
                  hTd _ 88 72 _ (by decide) (by decide) (Or.inr (by decide))]
                rw [SvmState.readU64_writeU64_disjoint _ _
                  (target + ABI.accLamportsOffset) _
                  (by
                    rcases hdisjR 72 (by decide) (by decide) with hh | hh
                    · exact Or.inr hh
                    · exact Or.inl hh) hrec (hT 72 (by decide)).2]
                exact SvmState.readU64_writeU64_same _ _ _
              · -- recipient lamports
                rw [hAssoc 24, hRd _ _ _ (by decide) (by decide),
                  hAssoc 16, hRd _ _ _ (by decide) (by decide),
                  hAssoc 8, hRd _ _ _ (by decide) (by decide),
                  hRd _ 40 _ (by decide) (by decide),
                  hRd _ 80 _ (by decide) (by decide),
                  hRd _ 88 _ (by decide) (by decide)]
                exact SvmState.readU64_writeU64_same _ _ _
              · -- data_len
                rw [hAssoc 24, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 16, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 8, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 40 80 _ (by decide) (by decide) (Or.inl (by decide))]
                exact SvmState.readU64_writeU64_same _ _ _
              · -- owner bytes
                intro k hk
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hx : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := by
                  rw [hAssoc k, (hT (40 + k) (by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
                    omega)).1]
                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
                  omega
                -- Peel owner writes from the outside; the word containing
                -- the byte zeroes it, later words are outside it.
                by_cases hk1 : k.toNat < 8
                · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                      (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega)),
                    SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 16) _ _
                      (by rw [hAssoc 16]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 16, (hT _ (by decide)).1]; omega)),
                    SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 8) _ _
                      (by rw [hAssoc 8]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 8, (hT _ (by decide)).1]; omega))]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [(hT 40 (by decide)).1]; omega)
                    (by rw [(hT 40 (by decide)).1, hx]; omega)
                    (by rw [(hT 40 (by decide)).1, hx]; omega)
                · by_cases hk2 : k.toNat < 16
                  · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                        (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                        (Or.inl (by
                          apply UInt64.lt_iff_toNat_lt.mpr
                          rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega)),
                      SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 16) _ _
                        (by rw [hAssoc 16]; exact (hT _ (by decide)).2)
                        (Or.inl (by
                          apply UInt64.lt_iff_toNat_lt.mpr
                          rw [hx, hAssoc 16, (hT _ (by decide)).1]; omega))]
                    exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hAssoc 8, (hT _ (by decide)).1]; omega)
                      (by rw [hAssoc 8, (hT _ (by decide)).1, hx]; omega)
                      (by rw [hAssoc 8, (hT _ (by decide)).1, hx]; omega)
                  · by_cases hk3 : k.toNat < 24
                    · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                          (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                          (Or.inl (by
                            apply UInt64.lt_iff_toNat_lt.mpr
                            rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega))]
                      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                        (by rw [hAssoc 16, (hT _ (by decide)).1]; omega)
                        (by rw [hAssoc 16, (hT _ (by decide)).1, hx]; omega)
                        (by rw [hAssoc 16, (hT _ (by decide)).1, hx]; omega)
                    · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                        (by rw [hAssoc 24, (hT _ (by decide)).1]; omega)
                        (by rw [hAssoc 24, (hT _ (by decide)).1, hx]; omega)
                        (by rw [hAssoc 24, (hT _ (by decide)).1, hx]; omega)
            · -- Same, without the conditional data write.
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hAssoc 24, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 16, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 8, hTd _ _ 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 40 72 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 80 72 _ (by decide) (by decide) (Or.inr (by decide))]
                rw [SvmState.readU64_writeU64_disjoint _ _
                  (target + ABI.accLamportsOffset) _
                  (by
                    rcases hdisjR 72 (by decide) (by decide) with hh | hh
                    · exact Or.inr hh
                    · exact Or.inl hh) hrec (hT 72 (by decide)).2]
                exact SvmState.readU64_writeU64_same _ _ _
              · rw [hAssoc 24, hRd _ _ _ (by decide) (by decide),
                  hAssoc 16, hRd _ _ _ (by decide) (by decide),
                  hAssoc 8, hRd _ _ _ (by decide) (by decide),
                  hRd _ 40 _ (by decide) (by decide),
                  hRd _ 80 _ (by decide) (by decide)]
                exact SvmState.readU64_writeU64_same _ _ _
              · rw [hAssoc 24, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 16, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hAssoc 8, hTd _ _ 80 _ (by decide) (by decide) (Or.inl (by decide)),
                  hTd _ 40 80 _ (by decide) (by decide) (Or.inl (by decide))]
                exact SvmState.readU64_writeU64_same _ _ _
              · intro k hk
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hx : (target + ABI.accOwnerOffset + k).toNat =
                    target.toNat + 40 + k.toNat := by
                  rw [hAssoc k, (hT (40 + k) (by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
                    omega)).1]
                  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
                  omega
                by_cases hk1 : k.toNat < 8
                · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                      (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega)),
                    SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 16) _ _
                      (by rw [hAssoc 16]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 16, (hT _ (by decide)).1]; omega)),
                    SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 8) _ _
                      (by rw [hAssoc 8]; exact (hT _ (by decide)).2)
                      (Or.inl (by
                        apply UInt64.lt_iff_toNat_lt.mpr
                        rw [hx, hAssoc 8, (hT _ (by decide)).1]; omega))]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [(hT 40 (by decide)).1]; omega)
                    (by rw [(hT 40 (by decide)).1, hx]; omega)
                    (by rw [(hT 40 (by decide)).1, hx]; omega)
                · by_cases hk2 : k.toNat < 16
                  · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                        (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                        (Or.inl (by
                          apply UInt64.lt_iff_toNat_lt.mpr
                          rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega)),
                      SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 16) _ _
                        (by rw [hAssoc 16]; exact (hT _ (by decide)).2)
                        (Or.inl (by
                          apply UInt64.lt_iff_toNat_lt.mpr
                          rw [hx, hAssoc 16, (hT _ (by decide)).1]; omega))]
                    exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hAssoc 8, (hT _ (by decide)).1]; omega)
                      (by rw [hAssoc 8, (hT _ (by decide)).1, hx]; omega)
                      (by rw [hAssoc 8, (hT _ (by decide)).1, hx]; omega)
                  · by_cases hk3 : k.toNat < 24
                    · rw [SvmState.mem_writeU64_outside _ (target + ABI.accOwnerOffset + 24) _ _
                          (by rw [hAssoc 24]; exact (hT _ (by decide)).2)
                          (Or.inl (by
                            apply UInt64.lt_iff_toNat_lt.mpr
                            rw [hx, hAssoc 24, (hT _ (by decide)).1]; omega))]
                      exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                        (by rw [hAssoc 16, (hT _ (by decide)).1]; omega)
                        (by rw [hAssoc 16, (hT _ (by decide)).1, hx]; omega)
                        (by rw [hAssoc 16, (hT _ (by decide)).1, hx]; omega)
                    · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                        (by rw [hAssoc 24, (hT _ (by decide)).1]; omega)
                        (by rw [hAssoc 24, (hT _ (by decide)).1, hx]; omega)
                        (by rw [hAssoc 24, (hT _ (by decide)).1, hx]; omega)
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
