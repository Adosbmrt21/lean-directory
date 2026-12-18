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

theorem uint8_toNat_ne_zero {b : UInt8} (h : b ≠ 0) : b.toNat ≠ 0 := by
  intro hz
  apply h
  have h1 : UInt8.ofNat b.toNat = b := by simp
  rw [hz] at h1
  exact h1.symm

theorem decCompact_spec {bs r : Bytes} {n : Nat} (h : decCompact bs = some (n, r)) :
    bs = encCompact n ++ r ∧ n < 65536 := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 bs =>
    by_cases hb0 : b0 < 0x80
    · have hb0' : b0.toNat < 128 := hb0
      have hdec : decCompact (b0 :: bs) = some (b0.toNat, bs) := by
        simp [decCompact, hb0]
      rw [hdec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [encCompact, hb0'], by omega⟩
    · have hb0' : ¬ b0.toNat < 128 := hb0
      have hb0le : b0.toNat < 256 := UInt8.toNat_lt b0
      cases bs with
      | nil => simp [decCompact, hb0] at h
      | cons b1 bs =>
        by_cases hb1 : b1 < 0x80
        · have hb1' : b1.toNat < 128 := hb1
          by_cases hb1z : b1 = 0
          · simp [decCompact, hb0, hb1z] at h
          · have hb1z' : b1.toNat ≠ 0 := uint8_toNat_ne_zero hb1z
            have hdec : decCompact (b0 :: b1 :: bs) =
                some (b0.toNat - 0x80 + 128 * b1.toNat, bs) := by
              simp [decCompact, hb0, hb1, hb1z]
            rw [hdec] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat) < 0x80 := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have e0 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128) = b0 := by
              have e : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
              rw [e]; simp
            have e1 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) / 128) = b1 := by
              have e : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
              rw [e]; simp
            refine ⟨?_, by omega⟩
            unfold encCompact
            rw [ite_eq_right hn1, ite_eq_left hn2, e0, e1]
            rfl
        · have hb1' : ¬ b1.toNat < 128 := hb1
          have hb1le : b1.toNat < 256 := UInt8.toNat_lt b1
          cases bs with
          | nil => simp [decCompact, hb0, hb1] at h
          | cons b2 bs =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, hb0, hb1, hb2] at h
            · have hb2z : b2.toNat ≠ 0 :=
                uint8_toNat_ne_zero (fun hz => hb2 (Or.inl hz))
              have hb2le : ¬ b2.toNat > 3 := fun hb => hb2 (Or.inr hb)
              have hdec : decCompact (b0 :: b1 :: b2 :: bs) =
                  some (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat, bs) := by
                simp [decCompact, hb0, hb1, hb2]
              rw [hdec] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) < 0x80 := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) < 0x4000 := by omega
              have e0 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) % 128 + 128) = b0 := by
                have e : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                    16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
                rw [e]; simp
              have e1 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) / 128 % 128 + 128) = b1 := by
                have e : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                    16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
                rw [e]; simp
              have e2 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                  16384 * b2.toNat) / 16384) = b2 := by
                have e : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) +
                    16384 * b2.toNat) / 16384 = b2.toNat := by omega
                rw [e]; simp
              refine ⟨?_, by omega⟩
              unfold encCompact
              rw [ite_eq_right hn1, ite_eq_right hn2, e0, e1, e2]
              rfl

def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

def encBody (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++ encCompact ixs.length ++
    (ixs.map encIx).flatten

def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++ encBody m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

theorem map_ofNat_toNat (as : Bytes) : (as.map UInt8.toNat).map UInt8.ofNat = as := by
  simp [List.map_map, Function.comp_def]

theorem readKeys_spec : ∀ (n : Nat) (bs : Bytes) (ks : List Pubkey) (r : Bytes),
    readKeys n bs = some (ks, r) → bs = ks.flatten ++ r ∧ ks.length = n
  | 0, bs, ks, r, h => by
    simp only [readKeys, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, ks, r, h => by
    unfold readKeys at h
    cases ht : takeN 32 bs with
    | none => simp [ht, bind, Option.bind] at h
    | some p =>
      obtain ⟨k, r₁⟩ := p
      simp only [ht, bind, Option.bind] at h
      cases hk : readKeys n r₁ with
      | none => simp [hk] at h
      | some p =>
        obtain ⟨ks', r₂⟩ := p
        simp only [hk, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, -⟩ := takeN_spec ht
        obtain ⟨hr₁, hklen⟩ := readKeys_spec n r₁ ks' r₂ hk
        refine ⟨?_, by simp [hklen]⟩
        rw [hbs, hr₁]
        simp [List.flatten_cons, List.append_assoc]

theorem readIx_spec {bs r : Bytes} {ix : CIx} (h : readIx bs = some (ix, r)) :
    bs = encIx ix ++ r := by
  unfold readIx at h
  cases h1 : readLE 1 bs with
  | none => simp [h1, bind, Option.bind] at h
  | some p =>
    obtain ⟨pi, r₁⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : decCompact r₁ with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨na, r₂⟩ := p
      simp only [h2] at h
      cases h3 : takeN na r₂ with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨as, r₃⟩ := p
        simp only [h3] at h
        cases h4 : decCompact r₃ with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨nd, r₄⟩ := p
          simp only [h4] at h
          cases h5 : takeN nd r₄ with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨d, r₅⟩ := p
            simp only [h5] at h
            simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hbs, -⟩ := readLE_spec h1
            obtain ⟨hr₁, -⟩ := decCompact_spec h2
            obtain ⟨hr₂, haslen⟩ := takeN_spec h3
            obtain ⟨hr₃, -⟩ := decCompact_spec h4
            obtain ⟨hr₄, hdlen⟩ := takeN_spec h5
            show bs = encLE 1 pi ++ encCompact (as.map UInt8.toNat).length ++
              (as.map UInt8.toNat).map UInt8.ofNat ++ encCompact d.length ++ d ++ r₅
            rw [hbs, hr₁, hr₂, hr₃, hr₄]
            simp [List.length_map, haslen, hdlen, Function.comp_def, List.append_assoc]

theorem readIxs_spec : ∀ (n : Nat) (bs : Bytes) (ixs : List CIx) (r : Bytes),
    readIxs n bs = some (ixs, r) → bs = (ixs.map encIx).flatten ++ r ∧ ixs.length = n
  | 0, bs, ixs, r, h => by
    simp only [readIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, ixs, r, h => by
    unfold readIxs at h
    cases ht : readIx bs with
    | none => simp [ht, bind, Option.bind] at h
    | some p =>
      obtain ⟨ix, r₁⟩ := p
      simp only [ht, bind, Option.bind] at h
      cases hk : readIxs n r₁ with
      | none => simp [hk] at h
      | some p =>
        obtain ⟨ixs', r₂⟩ := p
        simp only [hk, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr₁, hklen⟩ := readIxs_spec n r₁ ixs' r₂ hk
        refine ⟨?_, by simp [hklen]⟩
        rw [readIx_spec ht, hr₁]
        simp [List.flatten_cons, List.append_assoc]
theorem decodeBody_spec {bs r : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (hdr, keys, bh, ixs, r)) :
    bs = encBody hdr keys bh ixs ++ r := by
  unfold decodeBody at h
  cases h1 : readLE 1 bs with
  | none => simp [h1, bind, Option.bind] at h
  | some p =>
    obtain ⟨s, r₁⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : readLE 1 r₁ with
    | none => simp [h2] at h
    | some p =>
      obtain ⟨ros, r₂⟩ := p
      simp only [h2] at h
      cases h3 : readLE 1 r₂ with
      | none => simp [h3] at h
      | some p =>
        obtain ⟨rou, r₃⟩ := p
        simp only [h3] at h
        cases h4 : decCompact r₃ with
        | none => simp [h4] at h
        | some p =>
          obtain ⟨nk, r₄⟩ := p
          simp only [h4] at h
          cases h5 : readKeys nk r₄ with
          | none => simp [h5] at h
          | some p =>
            obtain ⟨keys', r₅⟩ := p
            simp only [h5] at h
            cases h6 : takeN 32 r₅ with
            | none => simp [h6] at h
            | some p =>
              obtain ⟨bh', r₆⟩ := p
              simp only [h6] at h
              cases h7 : decCompact r₆ with
              | none => simp [h7] at h
              | some p =>
                obtain ⟨ni, r₇⟩ := p
                simp only [h7] at h
                cases h8 : readIxs ni r₇ with
                | none => simp [h8] at h
                | some p =>
                  obtain ⟨ixs', r₈⟩ := p
                  simp only [h8] at h
                  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  obtain ⟨hbs, -⟩ := readLE_spec h1
                  obtain ⟨hr₁, -⟩ := readLE_spec h2
                  obtain ⟨hr₂, -⟩ := readLE_spec h3
                  obtain ⟨hr₃, -⟩ := decCompact_spec h4
                  obtain ⟨hr₄, hklen⟩ := readKeys_spec nk r₄ keys' r₅ h5
                  obtain ⟨hr₅, -⟩ := takeN_spec h6
                  obtain ⟨hr₆, -⟩ := decCompact_spec h7
                  obtain ⟨hr₇, hilen⟩ := readIxs_spec ni r₇ ixs' r₈ h8
                  show bs = encLE 1 s ++ encLE 1 ros ++ encLE 1 rou ++ encCompact keys'.length ++
                    keys'.flatten ++ bh' ++ encCompact ixs'.length ++ (ixs'.map encIx).flatten ++ r₈
                  rw [hbs, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇]
                  simp [hklen, hilen, List.append_assoc]

theorem lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hc : decCompact r with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨k, rest⟩ := p
    simp only [hc] at h
    cases k with
    | zero =>
      cases rest with
      | nil =>
        have hspec := (decCompact_spec hc).1
        simpa [encCompact] using hspec
      | cons x xs => simp at h
    | succ k => simp at h

theorem decodeMessage_spec {bs : Bytes} {m : Msg} (h : decodeMessage bs = .ok m) :
    bs = encMsg m := by
  cases bs with
  | nil => simp [decodeMessage, bind, Except.bind] at h
  | cons b0 bs =>
    by_cases hb : b0 < 0x80
    · simp only [decodeMessage, hb, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
      cases hbody : decodeBody (b0 :: bs) with
      | none => simp [hbody, need] at h
      | some p =>
        obtain ⟨hdr, keys, bh, ixs, rest⟩ := p
        simp only [hbody, need] at h
        by_cases hrest : rest = []
        · subst hrest
          simp at h
          subst h
          have hspec := decodeBody_spec hbody
          simp [encMsg, hspec]
        · simp [hrest] at h
    · by_cases hb2 : b0 = 0x80
      · subst hb2
        have hnb : ¬ (0x80 : UInt8) < 0x80 := by decide
        simp only [decodeMessage, hnb, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
        cases hbody : decodeBody bs with
        | none => simp [hbody, need] at h
        | some p =>
          obtain ⟨hdr, keys, bh, ixs, rest⟩ := p
          simp only [hbody, need] at h
          cases htail : lookupsTail rest with
          | error e => simp [htail] at h
          | ok u =>
            cases u
            simp only [htail, Except.ok.injEq] at h
            subst h
            have hspec := decodeBody_spec hbody
            have hrest := lookupsTail_spec htail
            simp [encMsg, hspec, hrest]
      · simp only [decodeMessage, hb, hb2, bind, Except.bind,
          ↓reduceIte] at h
        cases h

theorem decodeTx_spec {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  unfold decodeTx at h
  cases hc : decCompact b with
  | none => simp [hc, need, bind, Except.bind] at h
  | some p =>
    obtain ⟨ns, r₁⟩ := p
    simp only [hc, need, bind, Except.bind] at h
    cases ht : takeN (64 * ns) r₁ with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨sigs, body⟩ := p
      simp only [ht] at h
      cases hm : decodeMessage body with
      | error e => simp [hm] at h
      | ok m' =>
        simp only [hm] at h
        by_cases hns : ns = m'.header.numSig
        · have hne : ¬ ns ≠ m'.header.numSig := by simp [hns]
          simp only [hne, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hb, -⟩ := decCompact_spec hc
          obtain ⟨hr₁, hsiglen⟩ := takeN_spec ht
          have hbody := decodeMessage_spec hm
          refine ⟨sigs, by rw [hsiglen, hns], ?_⟩
          rw [hb, hr₁, hbody, hns]
          simp [List.append_assoc]
        · simp [hns] at h

end BountyAux

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := BountyAux.decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := BountyAux.decodeTx_spec h'
  exact ⟨sigs, sigs', BountyAux.encMsg m, hlen, hlen', hb, hb'⟩
