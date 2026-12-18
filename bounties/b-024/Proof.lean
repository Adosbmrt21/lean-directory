import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- Writable implies readable for the same range.
  have readable : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hcond⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hcond ⊢
    exact ⟨hcond.1.1, hcond.2⟩
  -- The store step, in closed form.
  have hstx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  -- Round trip at every width, for the truncated value.
  have hround : ∀ (m : Mem) (a v : Nat),
      readByWidth (writeByWidth m a (v % 2 ^ (w.bytes * 8)) w) a w =
        v % 2 ^ (w.bytes * 8) := by
    intro m a v
    cases w with
    | byte =>
      show readU8 (writeU8 m a (v % 2 ^ (1 * 8))) a = v % 2 ^ (1 * 8)
      exact readU8_writeU8_same m a _ (Nat.mod_lt _ (by decide))
    | half =>
      show readU16 (writeU16 m a (v % 2 ^ (2 * 8))) a = v % 2 ^ (2 * 8)
      unfold readU16
      show (writeU16 m a (v % 65536)).read a % 256 +
          (writeU16 m a (v % 65536)).read (a + 1) % 256 * 0x100 = v % 65536
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have hv : v % 65536 < 65536 := Nat.mod_lt _ (by decide)
      omega
    | word =>
      show readU32 (writeU32 m a (v % 2 ^ (4 * 8))) a = v % 2 ^ (4 * 8)
      exact readU32_writeU32_same m a _ (Nat.mod_lt _ (by decide))
    | dword =>
      show readU64 (writeU64 m a (v % 2 ^ (8 * 8))) a = v % 2 ^ (8 * 8)
      exact readU64_writeU64_same m a _ (Nat.mod_lt _ (by decide))
  rw [hstx]
  simp only [step]
  rw [sameAddr, readable]
  simp only [↓reduceIte]
  show (s.regs.set dst' _).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hround s.mem _ _
