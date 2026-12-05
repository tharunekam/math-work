import FleetHelpers.SixColorClassification

namespace FleetHelpers.SixColorMasks

def relabel (w : Nat) (i : Fin 6) : Fin 6 := ⟨(w / 8^i.val % 8) % 6, Nat.mod_lt _ (by decide)⟩

def Iso (m n w : Nat) : Prop :=
  (∀ i j : Fin 6,relabel w i=relabel w j → i=j) ∧
  (∀ j : Fin 6,∃ i : Fin 6,relabel w i=j) ∧
  ∀ i j k : Fin 6,allowed m i.val j.val k.val =
    allowed n (relabel w i).val (relabel w j).val (relabel w k).val

instance (m n w : Nat) : Decidable (Iso m n w) := by unfold Iso; infer_instance

def transports : List (Nat × Nat × Nat) :=
  [(204,204,181896),(412,412,181896),(457,412,181889),(604,412,153224),(709,412,153217),(1196,412,181448),(1226,412,181441),(1849,412,80193),(1939,412,80200),(2156,412,152776),(2246,412,152769),(2869,412,108865),(2899,412,108872),(3386,412,80641),(3491,412,80648),(3638,412,109313),(3683,412,109320),(3891,204,109320)]

theorem indices : transports.map Prod.fst = winners := by decide +kernel

set_option maxHeartbeats 0 in
theorem transport_checked : transports.all (fun r =>
    (r.2.1 == 204 || r.2.1 == 412) && decide (Iso r.1 r.2.1 r.2.2)) = true := by
  decide +kernel

theorem two_types (m : Nat) (hm : m<4096) (pass : good m=true) :
    ∃ w : Nat, Iso m 204 w ∨ Iso m 412 w := by
  rw [exact_listing m hm] at pass
  have member : m ∈ transports.map Prod.fst := by rw [indices]; simpa using pass
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp member
  obtain ⟨v,t,w⟩ := r
  change v=m at eq
  subst v
  have pinned := List.all_eq_true.mp transport_checked (m,t,w) hr
  have result : (t=204 ∨ t=412) ∧ Iso m t w := by simpa using pinned
  exact ⟨w,result.1.elim (fun e => Or.inl (e ▸ result.2)) (fun e => Or.inr (e ▸ result.2))⟩

private theorem distinct_rows : ∀ i j : Fin 6, i≠j →
    ∃ k : Fin 6, out 412 i.val k.val ≠ out 412 j.val k.val := by decide +kernel

private theorem twin_rows : ∀ i : Fin 6, out 204 0 i.val = out 204 1 i.val := by decide +kernel

/-- The two representative tensors are inequivalent under every surjection
that preserves ordered triples, even without fixing the missing matching. -/
theorem distinct_types (f : Fin 6 → Fin 6) (onto : ∀ j,∃ i,f i=j)
    (preserve : ∀ i j k : Fin 6, allowed 412 i.val j.val k.val = allowed 204 (f i).val (f j).val (f k).val) : False := by
  obtain ⟨u,hu⟩ := onto 0
  obtain ⟨v,hv⟩ := onto 1
  have uv : u≠v := by rintro rfl; rw [hu] at hv; exact (by decide : (0 : Fin 6) ≠ 1) hv
  obtain ⟨k,dist⟩ := distinct_rows u v uv
  have a := preserve u u k
  have b := preserve v v k
  rw [hu] at a
  rw [hv] at b
  simp only [allowed,beq_self_eq_true,if_true] at a b
  exact dist (a.trans ((twin_rows (f k)).trans b.symm))

#print axioms two_types
#print axioms distinct_types
end FleetHelpers.SixColorMasks
