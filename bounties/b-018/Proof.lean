import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

/-- Invariant carried through a run of approve/reject votes. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem voteInv_step (ms : Multisig) (q q' : Proposal)
    (v : Bool × Pubkey × Int) (hq : VoteInv ms q)
    (h : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) = .ok q') :
    VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _hthr⟩ := hq
  obtain ⟨b, member, now⟩ := v
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        have hk' : k ∈ q.approved := by
          unfold proposalReject at h
          split at h; · cases h
          split at h; · cases h
          cases hst : q.status with
          | active ts =>
              rw [hst] at h
              dsimp only at h
              split at h; · cases h
              split at h; · cases h
              cases h
              exact mem_removeKey_imp member k q.approved hk
          | _ => rw [hst] at h; cases h
        exact hvote k hk'
      · intro ts happ
        exfalso
        unfold proposalReject at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active ts' =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            dsimp only at happ
            split at happ
            · cases happ
            · cases happ
        | _ => rw [hst] at h; cases h
  | true =>
      simp only [↓reduceIte] at h
      obtain ⟨hndA', hndR', hdisj'⟩ :=
        proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
      have hmember : ms.memberHasPermission member .vote = true :=
        (proposalApprove_requires_vote ms q q' member now h).2
      refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
      · intro k hk
        -- q'.approved is insertKeySorted member q.approved
        have hk' : k = member ∨ k ∈ q.approved := by
          unfold proposalApprove at h
          split at h; · cases h
          split at h; · cases h
          cases hst : q.status with
          | active ts =>
              rw [hst] at h
              dsimp only at h
              split at h; · cases h
              split at h; · cases h
              cases h
              exact (mem_insertKeySorted member k q.approved).mp hk
          | _ => rw [hst] at h; cases h
        cases hk' with
        | inl hkm => rw [hkm]; exact hmember
        | inr hka => exact hvote k hka
      · intro ts happ
        exact proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem voteInv_run (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      VoteInv ms p
  | [], q, p, hq, h => by
      simp only [List.foldlM_nil, pure, Except.pure] at h
      cases h
      exact hq
  | v :: vs, q, p, hq, h => by
      simp only [List.foldlM_cons] at h
      -- h : (step q v >>= foldlM ... vs) = .ok p, in the Except monad
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                     else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
          rw [hstep] at h
          cases h
      | ok q' =>
          rw [hstep] at h
          exact voteInv_run ms vs q' p (voteInv_step ms q q' v hq hstep) h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' hst
    cases hst
  have hinv := voteInv_run ms votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩
