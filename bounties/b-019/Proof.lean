import LeanBunker.Action

open LeanSVM LeanSVM.Verify

/-- A successful `takeOpt` reads a 0/1 flag at `p + off`, advances past the flag and,
    iff the flag is 1, past the `size`-byte value, and does not change the state. -/
private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
      r.2.2 = off + 1 + (if r.1 then size else 0) ∧ s' = s := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  obtain ⟨_, _, ⟨_, rfl⟩, flag, s2, ⟨hflag, rfl⟩, hrest⟩ := h
  by_cases hf : flag = 0
  · subst hf
    simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    exact ⟨hflag.symm, by simp, rfl⟩
  · have hne : (flag == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact hf
    simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff,
      pure_ok_iff] at hrest
    obtain ⟨_, _, ⟨hcond, rfl⟩, rfl, rfl⟩ := hrest
    have hflag1 : flag = 1 := by
      have h1 := (Bool.and_eq_true _ _).mp hcond
      exact beq_iff_eq.mp h1.1
    subst hflag1
    exact ⟨hflag.symm, by simp, rfl⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  obtain ⟨_, _, ⟨_, rfl⟩, tag, s2, ⟨_htag, rfl⟩, hrest⟩ := h
  by_cases h0 : tag = 0
  · simp only [LeanBunker.Action.TAG_WITHDRAW, beq_iff_eq] at hrest
    simp only [h0, ↓reduceIte, bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff] at hrest
    obtain ⟨_, _, ⟨hlen, rfl⟩, lamports, s3, ⟨_, rfl⟩, rfl, rfl⟩ := hrest
    exact Or.inl ⟨rfl, beq_iff_eq.mp hlen⟩
  by_cases h1 : tag = 1
  · simp only [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
      beq_iff_eq, h0, ↓reduceIte] at hrest
    simp only [h1, ↓reduceIte, bind_ok_iff, require_ok_iff, pure_ok_iff] at hrest
    obtain ⟨_, _, ⟨hlen, rfl⟩, rfl, rfl⟩ := hrest
    exact Or.inr (Or.inl ⟨rfl, beq_iff_eq.mp hlen⟩)
  by_cases h2 : tag = 2
  · simp only [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
      LeanBunker.Action.TAG_SET_LOCKUP, beq_iff_eq, h0, h1, ↓reduceIte] at hrest
    rw [ite_eq_left h2] at hrest
    simp only [bind_ok_iff, require_ok_iff] at hrest
    obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s1, ht1, ⟨hasEpoch, epOff, o2⟩, s2, ht2,
      ⟨hasCustodian, cuOff, o3⟩, s3, ht3, _, _, ⟨hlen, rfl⟩, hfinal⟩ := hrest
    obtain ⟨hflag1, ho1, rfl⟩ := takeOpt_ok ht1
    obtain ⟨hflag2, ho2, rfl⟩ := takeOpt_ok ht2
    obtain ⟨hflag3, ho3, rfl⟩ := takeOpt_ok ht3
    dsimp only at hflag1 ho1 hflag2 ho2 hflag3 ho3
    have e1 : o1 = 34 + (if hasUnixTs then 8 else 0) := by
      rw [ho1]; cases hasUnixTs <;> rfl
    have e2 : o2 = 35 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) := by
      rw [ho2, e1]; cases hasUnixTs <;> cases hasEpoch <;> rfl
    have e3 : o3 = 36 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) +
        (if hasCustodian then 32 else 0) := by
      rw [ho3, e2]; cases hasUnixTs <;> cases hasEpoch <;> cases hasCustodian <;> rfl
    rw [e1, ← UInt64.add_assoc] at hflag2
    rw [e2, ← UInt64.add_assoc, ← UInt64.add_assoc] at hflag3
    have hlen' : len = 36 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) +
        (if hasCustodian then 32 else 0) := by
      rw [← e3]; exact (beq_iff_eq.mp hlen).symm
    cases hasUnixTs <;> cases hasEpoch <;>
      simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff, ↓reduceIte] at hfinal <;>
      obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := hfinal <;>
      exact Or.inr (Or.inr (Or.inl ⟨h2, hflag1, hflag2, hflag3, hlen'⟩))
  by_cases h3 : tag = 3
  · simp only [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
      LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
      beq_iff_eq, h0, h1, h2, ↓reduceIte] at hrest
    simp only [h3, ↓reduceIte, bind_ok_iff, require_ok_iff, loadU8_ok_iff, pure_ok_iff] at hrest
    obtain ⟨_, _, ⟨hlen, rfl⟩, index, s3, ⟨_, rfl⟩, rfl, rfl⟩ := hrest
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
    have hlen' := beq_iff_eq.mp hlen
    rw [hlen']
    rfl
  by_cases h4 : tag = 4
  · simp only [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
      LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
      LeanBunker.Action.TAG_SET_THRESHOLD,
      beq_iff_eq, h0, h1, h2, h3, ↓reduceIte] at hrest
    simp only [h4, ↓reduceIte, bind_ok_iff, require_ok_iff, loadU8_ok_iff, pure_ok_iff] at hrest
    obtain ⟨_, _, ⟨hlen, rfl⟩, threshold, s3, ⟨_, rfl⟩, rfl, rfl⟩ := hrest
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, beq_iff_eq.mp hlen⟩)))
  · simp only [LeanBunker.Action.TAG_WITHDRAW, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER,
      LeanBunker.Action.TAG_SET_LOCKUP, LeanBunker.Action.TAG_REPLACE_KEY,
      LeanBunker.Action.TAG_SET_THRESHOLD,
      beq_iff_eq, h0, h1, h2, h3, h4, ↓reduceIte, fail_ok_iff] at hrest
