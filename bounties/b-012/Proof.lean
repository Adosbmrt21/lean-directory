import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

/-- No execution of `m` fails with error code `0`, so a `runEntry` result of
    `(0, result)` really is a successful run. -/
private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

private theorem nze_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm s code s' hm_eq
  | ok a st =>
    rw [hm_eq] at h
    exact hf a st code s' h

private theorem nze_pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

private theorem nze_solanaPure {α : Type} (a : α) : NoZeroErr (SolanaM.pure a) := by
  intro s code s' h
  cases h

private theorem nze_fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    NoZeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hc

private theorem nze_require (cond : Bool) {code : UInt64} (hc : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond <;> cases h
  exact hc

private theorem nze_ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : NoZeroErr t) (he : NoZeroErr e) : NoZeroErr (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht s code s' h
  · simp only [hc, ↓reduceIte] at h
    exact he s code s' h

private theorem nze_rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) := by
  intro s code s' h
  unfold rawLoadU8 at h
  cases h

private theorem nze_rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) := by
  intro s code s' h
  unfold rawLoadU64 at h
  cases h

private theorem nze_rawStoreU64 (ptr v : UInt64) : NoZeroErr (rawStoreU64 ptr v) := by
  intro s code s' h
  unfold rawStoreU64 at h
  cases h

private theorem nze_nextCursor (acc : AccountView) :
    NoZeroErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine nze_bind (nze_rawLoadU8 acc) fun _ => ?_
  refine nze_ite _ ?_ (nze_pure _)
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _

private theorem nze_skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      NoZeroErr (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact nze_pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine nze_bind (nze_nextCursor c) fun nxt => ih (r - 1) nxt ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

private theorem nze_parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  unfold Input.parse2
  refine nze_bind (nze_rawLoadU64 input) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_nextCursor _) fun _ => ?_
  refine nze_bind (nze_nextCursor _) fun _ => ?_
  refine nze_bind (nze_skipAccounts _ _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _

private theorem nze_requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact nze_bind (nze_rawLoadU8 acc) fun _ => nze_require _ herr

private theorem nze_requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine nze_bind ?_ fun _ => nze_require _ herr
  exact nze_bind (nze_rawLoadU8 _) fun _ => nze_pure _

private theorem nze_requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine nze_bind ?_ fun _ => nze_require _ herr
  exact nze_bind (nze_rawLoadU8 _) fun _ => nze_pure _

private theorem nze_pubkeyEq (p1 p2 : Ptr) : NoZeroErr (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine nze_bind (nze_rawLoadU64 p1) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 p2) fun _ => ?_
  refine nze_ite _ (nze_pure _) ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_ite _ (nze_pure _) ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_ite _ (nze_pure _) ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_pure _

private theorem nze_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact nze_bind (nze_pubkeyEq p1 p2) fun _ => nze_require _ herr

private theorem nze_pubkeyCopy (dst src : Ptr) : NoZeroErr (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine nze_bind (nze_rawLoadU64 src) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 dst _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => nze_rawStoreU64 _ _

private theorem nze_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine nze_ite _ (nze_fail (by decide)) ?_
  refine nze_ite _ (nze_fail (by decide)) ?_
  refine nze_ite _ (nze_fail (by decide)) ?_
  refine nze_ite _ (nze_fail (by decide)) (nze_solanaPure _)

private theorem nze_initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZeroErr (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine nze_bind (nze_requireSigner quota (by decide)) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_pubkeyCopy _ _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => nze_rawStoreU64 _ _

private theorem nze_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_reserve _ _ _ _ _ _) fun _ => ?_
  refine nze_bind (nze_rawStoreU64 _ _) fun _ => nze_rawStoreU64 _ _

private theorem nze_entrypoint (input : Ptr) :
    NoZeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine nze_bind (nze_rawLoadU64 input) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_parse2 input) fun ⟨quota, authority, ix, programId⟩ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_requireNonDup quota (by decide)) fun _ => ?_
  refine nze_bind (nze_requireNonDup authority (by decide)) fun _ => ?_
  refine nze_bind (nze_requireWritable quota (by decide)) fun _ => ?_
  refine nze_bind (nze_requireSigner authority (by decide)) fun _ => ?_
  refine nze_bind (nze_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_require _ (by decide)) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_bind (nze_rawLoadU64 _) fun _ => ?_
  refine nze_ite _ (nze_initializeQuota quota authority _ _) ?_
  refine nze_ite _ (nze_reserveQuota quota authority _ _) (nze_fail (by decide))

/-- A `runEntry` result with code `0` is a successful run. -/
private theorem entrypoint_ok_of_runEntry {input : Ptr} {state result : SvmState}
    (accepted : SolanaM.runEntry (Foundra.SpendQuota.entrypoint input) state = (0, result)) :
    Foundra.SpendQuota.entrypoint input state = .ok () result := by
  unfold SolanaM.runEntry at accepted
  cases hentry : Foundra.SpendQuota.entrypoint input state with
  | ok u s' =>
    rw [hentry] at accepted
    cases u
    cases accepted
    rfl
  | err code s' =>
    rw [hentry] at accepted
    cases accepted
    exact absurd rfl (nze_entrypoint input state 0 result hentry)

/-- The accounts returned by `parse2`: the first is the first account slot and
    the second is its `nextCursor`; the state is unchanged. -/
private theorem parse2_fst_snd {input : Ptr} {state s' : SvmState}
    {quota authority : AccountView} {ix : ByteSlice} {programId : Ptr}
    (h : Input.parse2 input state = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input ∧
      AccountView.nextCursor (Input.firstAccount input) state = .ok authority state ∧
      s' = state := by
  unfold Input.parse2 at h
  obtain ⟨n, s1, hn, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = state := (PureM.numAccounts input).eq_state hn
  subst s1
  obtain ⟨_, s2, hreq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 : s2 = state := (PureM.require _ _).eq_state hreq
  subst s2
  dsimp only at h
  obtain ⟨acc1, s3, hnext, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs3 : s3 = state := (PureM.nextCursor _).eq_state hnext
  subst s3
  obtain ⟨after1, s4, hnext2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 : s4 = state := (PureM.nextCursor _).eq_state hnext2
  subst s4
  obtain ⟨after, s5, hskip, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs5 : s5 = state := (PureM.skipAccounts _ _).eq_state hskip
  subst s5
  obtain ⟨ixLen, s6, hlen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs6 : s6 = state := (PureM.rawLoadU64 _).eq_state hlen
  subst s6
  simp only [pure_ok_iff] at h
  obtain ⟨htuple, hs'⟩ := h
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨hquota, hauthority, -, -⟩ := htuple
  exact ⟨hquota, by rw [hauthority]; exact hnext, hs'⟩

/-- A successful entrypoint run: the second account signed, and the dispatch
    reached `initializeQuota` or `reserveQuota` on the first account, in the
    original state. -/
private theorem entrypoint_ok_cases {input : Ptr} {state result : SvmState}
    (h : Foundra.SpendQuota.entrypoint input state = .ok () result) :
    ∃ (authority : AccountView) (a b : UInt64),
      AccountView.nextCursor (Input.firstAccount input) state = .ok authority state ∧
        state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
        (Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority a b state =
            .ok () result ∨
          Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority a b state =
            .ok () result) := by
  unfold Foundra.SpendQuota.entrypoint at h
  obtain ⟨count, s1, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = state := (PureM.numAccounts input).eq_state hstep
  subst s1
  obtain ⟨_, s2, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 : s2 = state := (PureM.require _ _).eq_state hstep
  subst s2
  obtain ⟨⟨quota, authority, ix, programId⟩, s3, hparse, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hquota, hnext, hs3⟩ := parse2_fst_snd hparse
  subst hquota
  subst s3
  obtain ⟨_, s4, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 : s4 = state := (PureM.require _ _).eq_state hstep
  subst s4
  obtain ⟨_, s5, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs5 : s5 = state := (PureM.requireNonDup _ _).eq_state hstep
  subst s5
  obtain ⟨_, s6, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs6 : s6 = state := (PureM.requireNonDup _ _).eq_state hstep
  subst s6
  obtain ⟨_, s7, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs7 : s7 = state := (PureM.requireWritable _ _).eq_state hstep
  subst s7
  obtain ⟨_, s8, hsigner, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hsign, hs8⟩ : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s8 = state :=
    (requireSigner_ok_iff authority _ state s8).mp hsigner
  subst s8
  obtain ⟨_, s9, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs9 : s9 = state := (PureM.requireKeyEq _ _ _).eq_state hstep
  subst s9
  obtain ⟨size, s10, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs10 : s10 = state := (PureM.dataLen _).eq_state hstep
  subst s10
  obtain ⟨_, s11, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs11 : s11 = state := (PureM.require _ _).eq_state hstep
  subst s11
  obtain ⟨operation, s12, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs12 : s12 = state := (PureM.loadU64 _ _).eq_state hstep
  subst s12
  obtain ⟨a, s13, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs13 : s13 = state := (PureM.loadU64 _ _).eq_state hstep
  subst s13
  obtain ⟨b, s14, hstep, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs14 : s14 = state := (PureM.loadU64 _ _).eq_state hstep
  subst s14
  by_cases h1 : operation == 1
  · simp only [h1, ↓reduceIte] at h
    exact ⟨authority, a, b, hnext, hsign, Or.inl h⟩
  · by_cases h2 : operation == 2
    · simp only [h1, h2, ↓reduceIte] at h
      exact ⟨authority, a, b, hnext, hsign, Or.inr h⟩
    · simp [h1, h2, SolanaM.fail] at h

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨authority', a, b, hnext, hsign, hdispatch⟩ :=
    entrypoint_ok_cases (entrypoint_ok_of_runEntry accepted)
  have hauthority : authority' = authority := by
    rw [second] at hnext
    cases hnext
    rfl
  subst authority'
  refine ⟨hsign, ?_⟩
  rcases hdispatch with hinitialize | hreserve
  · -- `initializeQuota` requires version `0`, contradicting `initialized`.
    have hrejected := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority a b state (by rw [initialized]; decide)
    rw [SolanaM.runEntry, hinitialize] at hrejected
    dsimp only at hrejected
    exact absurd rfl hrejected.1
  · -- Peel `reserveQuota` up to its stored-authority key check.
    unfold Foundra.SpendQuota.reserveQuota at hreserve
    obtain ⟨version, s1, hstep, hreserve⟩ := (bind_ok_iff _ _ _ _ _).mp hreserve
    have hs1 : s1 = state := (PureM.readDataU64 _ _).eq_state hstep
    subst s1
    obtain ⟨_, s2, hstep, hreserve⟩ := (bind_ok_iff _ _ _ _ _).mp hreserve
    have hs2 : s2 = state := (PureM.require _ _).eq_state hstep
    subst s2
    obtain ⟨_, s3, hkey, -⟩ := (bind_ok_iff _ _ _ _ _).mp hreserve
    exact ((requireKeyEq_ok_iff _ _ _ state s3).mp hkey).1
