import OrderedSupports

namespace Fleet687.Rosser

variable {ι : Type*}

/-- With distinct inputs, each chosen list at its first discarded branch occurs once.
The second projection of the branch stores the unused suffix and is ignored here. -/
theorem cut_prefixes_nodup (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (ps : List ι) (distinct : ps.Nodup) (parity : Bool) (cost : Nat) :
    ((cuts stop gate charge ps parity cost).map Prod.fst).Nodup := by
  induction ps generalizing parity cost with
  | nil => simp [cuts]
  | cons p rest ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    let skipped := cuts stop gate charge rest parity cost
    let continued := cuts stop gate charge rest (!parity) (cost+charge p)
    have skipOK : (skipped.map Prod.fst).Nodup := ih unique parity cost
    have takeOK : (continued.map Prod.fst).Nodup := ih unique (!parity) (cost+charge p)
    have skipFresh {t : List ι} (h : t ∈ skipped.map Prod.fst) : p ∉ t := by
      obtain ⟨branch, mem, rfl⟩ := List.mem_map.mp h
      exact fun contains => fresh ((cut_sublist stop gate charge rest parity cost mem).subset contains)
    rw [cuts,List.map_append]
    by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
    · simp only [if_pos cut, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨skipOK, by simp, ?_⟩
      intro a ha b hb eq
      have singleton : b = [p] := by simpa using hb
      exact skipFresh ha (by rw [eq, singleton]; simp)
    · rw [if_neg cut]
      have mapped :
          (continued.map (fun t => (p :: t.1,t.2))).map Prod.fst =
            (continued.map Prod.fst).map (List.cons p) := by
        simp [List.map_map, Function.comp_def]
      change (skipped.map Prod.fst ++ (continued.map
        (fun t => (p :: t.1,t.2))).map Prod.fst).Nodup
      rw [mapped, List.nodup_append]
      refine ⟨skipOK, takeOK.map_on (fun a _ b _ eq => (List.cons.inj eq).2), ?_⟩
      intro a ha b hb eq
      obtain ⟨tail, _, rfl⟩ := List.mem_map.mp hb
      exact skipFresh ha (by rw [eq]; simp)

/-- Distinct ordinary sets of primes index all contributions to the boundary. -/
theorem cut_sets_nodup [DecidableEq ι] (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (ps : List ι) (distinct : ps.Nodup) (parity : Bool) (cost : Nat) :
    (((cuts stop gate charge ps parity cost).map Prod.fst).map List.toFinset).Nodup := by
  apply (cut_prefixes_nodup stop gate charge ps distinct parity cost).map_on
  intro a ha b hb equal
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
  apply ordered_subset_ext distinct (cut_sublist stop gate charge ps parity cost hs)
    (cut_sublist stop gate charge ps parity cost ht)
  intro p
  simpa using (Finset.ext_iff.mp equal p)

end Fleet687.Rosser

#print axioms Fleet687.Rosser.cut_prefixes_nodup
#print axioms Fleet687.Rosser.cut_sets_nodup
