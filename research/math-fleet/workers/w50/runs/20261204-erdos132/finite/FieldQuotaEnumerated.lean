import FieldQuotaCounts
import Mathlib.Data.List.Perm.Basic

namespace Erdos132.FieldQuota

@[expose] def digits (w n : Nat) : List Nat := (List.range n).map (digit w)

@[expose] def prefixColours (q : Root) (ws : List Nat) : List Nat :=
  digits q.word (q.size*(q.size-1)/2) ++ ws.flatMap (fun w => digits w q.size)

private theorem mapped_count (f : Nat → Nat) (xs : List Nat) (c : Nat) :
    (xs.map f).count c=(xs.filter (fun i => f i == c)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : f x=c
    · simp [List.count_cons,eq,ih]
    · simp [List.count_cons,eq,Ne.symm eq,ih]

theorem digit_count (w n c : Nat) : (digits w n).count c=count w n c :=
  mapped_count (digit w) (List.range n) c

private theorem joined_counts (ws : List Nat) (n c acc : Nat) :
    (ws.map (fun w => count w n c)).foldl (·+·) acc =
      acc+(ws.flatMap (fun w => digits w n)).count c := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.foldl_cons,List.flatMap_cons,List.count_append,ih,digit_count]
    omega

theorem observed_as_count (q : Root) (ws : List Nat) (c : Nat) :
    observed q ws c=(prefixColours q ws).count c := by
  simp only [observed,prefixColours,List.count_append,digit_count,joined_counts,Nat.zero_add]

theorem observed_permutation (q : Root) {u v : List Nat} (h : u.Perm v) (c : Nat) :
    observed q u c=observed q v c := by
  rw [observed_as_count,observed_as_count]
  unfold prefixColours
  exact ((h.flatMap_right (fun w => digits w q.size)).append_left _).count_eq c

theorem selected_perm (sites : Finset α) (word : α → Nat) (allowed : List Nat) (ws : List Nat)
    (covers : ∀ p∈sites, word p∈allowed) (nodup : ws.Nodup)
    (order : ∀ w, w∈ws ↔ w∈sites.image word) :
    (selectedWords sites word allowed).Perm ws := by
  classical
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) nodup).2
  intro w
  exact (mem_selected covers).trans (order w).symm

/-- A labelled list of all physical edges whose colours are arranged core first,
then cross edges, then exterior edges, supplies both numerical quotas at once. -/
theorem observed_of_all_pairs (q : Root) (ws outside all : List Nat)
    (enumerates : (prefixColours q ws++outside).Perm all)
    (rare : all.count 4≤7) (popular : ∀ k<4, 12≤all.count k) :
    observed q ws 4≤7 ∧ ∀ k<4, 12≤observed q ws k+outside.count k := by
  have counts (k) : observed q ws k+outside.count k=all.count k := by
    simpa only [observed_as_count,List.count_append] using enumerates.count_eq k
  constructor
  · have h := counts 4
    omega
  · intro k hk
    rw [counts k]
    exact popular k hk

end Erdos132.FieldQuota

#print axioms Erdos132.FieldQuota.digit_count
#print axioms Erdos132.FieldQuota.observed_as_count
#print axioms Erdos132.FieldQuota.observed_permutation
#print axioms Erdos132.FieldQuota.observed_of_all_pairs
