import LeanGuard

open LeanGuard

namespace BountyAux

theorem encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w → encLE w (decLE k) = k
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | w + 1, b :: bs, h => by
    have hlen : bs.length = w := by simpa using h
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have e1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have e2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp [encLE, decLE, e1, e2, encLE_decLE w bs hlen]

theorem decLE_lt : ∀ (k : Bytes), decLE k < 256 ^ k.length
  | [] => by simp [decLE]
  | b :: bs => by
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have ih := decLE_lt bs
    simp only [decLE, List.length_cons, Nat.pow_succ']
    omega

theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop w bs).symm, by simp [List.length_take, hw]⟩
  · simp only [hw, ↓reduceIte] at h
    cases h

theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat} (h : readLE w bs = some (n, r)) :
    bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_spec ht
    refine ⟨?_, ?_⟩
    · rw [hbs, encLE_decLE w k hklen]
    · have := decLE_lt k
      rwa [hklen] at this

theorem done_spec {α : Type} {a op : α} {r : Bytes} (h : done a r = some op) :
    r = [] ∧ a = op := by
  unfold done at h
  by_cases hr : r = []
  · simp only [hr, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hr, h⟩
  · simp only [hr, ↓reduceIte] at h
    cases h

end BountyAux

namespace BountyAux

theorem done_readLE {w : Nat} {bs : Bytes} {α : Type} {f : Nat → α} {op : α}
    (h : (do let (n, r) ← readLE w bs; done (f n) r) = some op) :
    ∃ n, op = f n ∧ bs = encLE w n ∧ n < 256 ^ w := by
  cases hr : readLE w bs with
  | none => simp [hr, bind, Option.bind] at h
  | some p =>
    obtain ⟨n, r⟩ := p
    simp only [hr, bind, Option.bind] at h
    obtain ⟨hr0, hop⟩ := done_spec h
    obtain ⟨hbs, hn⟩ := readLE_spec hr
    exact ⟨n, hop.symm, by rw [hbs, hr0, List.append_nil], hn⟩

theorem done_readLE_readLE {w₁ w₂ : Nat} {bs : Bytes} {α : Type} {f : Nat → Nat → α} {op : α}
    (h : (do let (a, r) ← readLE w₁ bs; let (d, r) ← readLE w₂ r; done (f a d) r) = some op) :
    ∃ a d, op = f a d ∧ bs = encLE w₁ a ++ encLE w₂ d ∧ a < 256 ^ w₁ ∧ d < 256 ^ w₂ := by
  cases hr : readLE w₁ bs with
  | none => simp [hr, bind, Option.bind] at h
  | some p =>
    obtain ⟨a, r⟩ := p
    simp only [hr, bind, Option.bind] at h
    obtain ⟨d, hop, hrbs, hd⟩ := done_readLE h
    obtain ⟨hbs, ha⟩ := readLE_spec hr
    exact ⟨a, d, hop, by rw [hbs, hrbs], ha, hd⟩

theorem done_takeN {w : Nat} {bs : Bytes} {α : Type} {f : Bytes → α} {op : α}
    (h : (do let (k, r) ← takeN w bs; done (f k) r) = some op) :
    ∃ k, op = f k ∧ bs = k ∧ k.length = w := by
  cases ht : takeN w bs with
  | none => simp [ht, bind, Option.bind] at h
  | some p =>
    obtain ⟨k, r⟩ := p
    simp only [ht, bind, Option.bind] at h
    obtain ⟨hr0, hop⟩ := done_spec h
    obtain ⟨hbs, hk⟩ := takeN_spec ht
    exact ⟨k, hop.symm, by rw [hbs, hr0, List.append_nil], hk⟩


theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · rename_i _x r'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i _x r'
    cases ht : takeN 32 r' with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r''⟩ := p
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hbs, hk⟩ := takeN_spec ht
      exact Or.inr ⟨key, rfl, hk, by rw [hbs]⟩
  · simp at h


theorem done_setAuthority {bs : Bytes} {α : Type} {f : Nat → Option Pubkey → α} {op : α}
    (h : (do
      let (t, r) ← readLE 1 bs
      let (k, r) ← decodeOptKey r
      done (f t k) r) = some op) :
    ∃ t k, op = f t k ∧ t < 256 ^ 1 ∧
      ((k = none ∧ bs = encLE 1 t ++ [0]) ∨
        ∃ key, k = some key ∧ key.length = 32 ∧ bs = encLE 1 t ++ (1 :: key)) := by
  cases ht : readLE 1 bs with
  | none => simp [ht, bind, Option.bind] at h
  | some p =>
    obtain ⟨t, r₁⟩ := p
    simp only [ht, bind, Option.bind] at h
    cases hk : decodeOptKey r₁ with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨k, r₂⟩ := p
      simp only [hk] at h
      obtain ⟨hr₂, hop⟩ := done_spec h
      obtain ⟨hbs, htlt⟩ := readLE_spec ht
      refine ⟨t, k, hop.symm, htlt, ?_⟩
      cases decodeOptKey_spec hk with
      | inl hnone =>
        obtain ⟨hk0, hr₁⟩ := hnone
        exact Or.inl ⟨hk0, by rw [hbs, hr₁, hr₂]⟩
      | inr hsome =>
        obtain ⟨key, hk0, hklen, hr₁⟩ := hsome
        exact Or.inr ⟨key, hk0, hklen, by rw [hbs, hr₁, hr₂]; simp⟩

theorem done_release {bs : Bytes} {α : Type}
    {f : Bytes → Bytes → Bytes → Bytes → Bytes → α} {op : α}
    (h : (do
      let (ph, r) ← takeN 32 bs
      let (pay, r) ← takeN 32 r
      let (salt, r) ← takeN 32 r
      let (n, r) ← readLE 4 r
      let (proof, r) ← takeN n r
      let (pv, r) ← takeN 105 r
      done (f ph pay salt proof pv) r) = some op) :
    ∃ ph pay salt proof pv, op = f ph pay salt proof pv ∧
      bs = ph ++ pay ++ salt ++ encLE 4 proof.length ++ proof ++ pv ∧
      ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧
      proof.length < 2 ^ 32 ∧ pv.length = 105 := by
  cases h1 : takeN 32 bs with
  | none => simp [h1, bind, Option.bind] at h
  | some p =>
    obtain ⟨ph, r₁⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : takeN 32 r₁ with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨pay, r₂⟩ := p
      simp only [h2] at h
      cases h3 : takeN 32 r₂ with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨salt, r₃⟩ := p
        simp only [h3] at h
        cases h4 : readLE 4 r₃ with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨n, r₄⟩ := p
          simp only [h4] at h
          cases h5 : takeN n r₄ with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨proof, r₅⟩ := p
            simp only [h5] at h
            cases h6 : takeN 105 r₅ with
            | none => simp [h6] at h
            | some p =>
              obtain ⟨pv, r₆⟩ := p
              simp only [h6] at h
              obtain ⟨hr₆, hop⟩ := done_spec h
              obtain ⟨hbs, hph⟩ := takeN_spec h1
              obtain ⟨hr₁, hpay⟩ := takeN_spec h2
              obtain ⟨hr₂, hsalt⟩ := takeN_spec h3
              obtain ⟨hr₃, hn⟩ := readLE_spec h4
              obtain ⟨hr₄, hproof⟩ := takeN_spec h5
              obtain ⟨hr₅, hpv⟩ := takeN_spec h6
              refine ⟨ph, pay, salt, proof, pv, hop.symm, ?_, hph, hpay, hsalt, ?_, hpv⟩
              · rw [hbs, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, ← hproof]
                simp
              · omega

theorem decodeSystem_canonical {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h
  · rename_i _x r
    obtain ⟨n, rfl, hrbs, hn⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show n < 2 ^ 64
    omega
  · simp at h

theorem decodeToken_canonical {d : Bytes} {op : Op} (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h
  · rename_i _x r
    obtain ⟨a, rfl, hrbs, ha⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show a < 2 ^ 64
    omega
  · rename_i _x r
    obtain ⟨a, d', rfl, hrbs, ha, hd⟩ := done_readLE_readLE h
    refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp, hrbs]⟩ <;> omega
  · rename_i _x r
    obtain ⟨a, rfl, hrbs, ha⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show a < 2 ^ 64
    omega
  · rename_i _x r
    obtain ⟨a, d', rfl, hrbs, ha, hd⟩ := done_readLE_readLE h
    refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp, hrbs]⟩ <;> omega
  · rename_i _x r
    obtain ⟨t, k, rfl, htlt, hk⟩ := done_setAuthority h
    refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
    · show t < 2 ^ 8
      omega
    · intro key hkey
      cases hk with
      | inl hnone => rw [hnone.1] at hkey; cases hkey
      | inr hsome =>
        obtain ⟨key', hk', hklen, -⟩ := hsome
        rw [hk'] at hkey
        cases hkey
        exact hklen
    · cases hk with
      | inl hnone =>
        obtain ⟨rfl, hrbs⟩ := hnone
        simp [encodeOp, hrbs]
      | inr hsome =>
        obtain ⟨key, rfl, -, hrbs⟩ := hsome
        simp [encodeOp, hrbs]
  · rename_i _x r
    obtain ⟨hr0, rfl⟩ := done_spec h
    exact ⟨rfl, trivial, by simp [encodeOp, hr0]⟩
  · rename_i _x r
    obtain ⟨a, rfl, hrbs, ha⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show a < 2 ^ 64
    omega
  · rename_i _x r
    obtain ⟨a, d', rfl, hrbs, ha, hd⟩ := done_readLE_readLE h
    refine ⟨rfl, ⟨?_, ?_⟩, by simp [encodeOp, hrbs]⟩ <;> omega
  · simp at h

theorem decodeComputeBudget_canonical {d : Bytes} {op : Op}
    (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h
  · rename_i _x r
    obtain ⟨u, rfl, hrbs, hu⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show u < 2 ^ 32
    omega
  · rename_i _x r
    obtain ⟨p, rfl, hrbs, hp⟩ := done_readLE h
    refine ⟨rfl, ?_, by simp [encodeOp, hrbs]⟩
    show p < 2 ^ 64
    omega
  · simp at h

theorem decodeAta_canonical {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  · simp at h

theorem decodeEsc_canonical {d : Bytes} {e : EscOp} (h : decodeEsc d = some e) :
    (Op.esc e).WellFormed ∧ encodeOp (.esc e) = d := by
  unfold decodeEsc at h
  split at h
  · rename_i _x r
    obtain ⟨a, rfl, hrbs, ha⟩ := done_takeN h
    exact ⟨ha, by simp [encodeOp, hrbs]⟩
  · rename_i _x r
    obtain ⟨k, rfl, hrbs, hk⟩ := done_takeN h
    exact ⟨hk, by simp [encodeOp, hrbs]⟩
  · rename_i _x r
    obtain ⟨ph, pay, salt, proof, pv, rfl, hrbs, hph, hpay, hsalt, hproof, hpv⟩ :=
      done_release h
    exact ⟨⟨hph, hpay, hsalt, hproof, hpv⟩, by simp [encodeOp, hrbs]⟩
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  · rename_i _x r
    obtain ⟨k, rfl, hrbs, hk⟩ := done_takeN h
    exact ⟨hk, by simp [encodeOp, hrbs]⟩
  · simp at h

end BountyAux

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact BountyAux.decodeSystem_canonical h
  | token => exact BountyAux.decodeToken_canonical h
  | computeBudget => exact BountyAux.decodeComputeBudget_canonical h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨hwf, henc⟩ := BountyAux.decodeEsc_canonical he
    exact ⟨rfl, hwf, henc⟩
  | ata => exact BountyAux.decodeAta_canonical h
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
