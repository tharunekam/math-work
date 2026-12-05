module

prelude
public import ManyFibers
public import ProductFamilies
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

private theorem unique_length {α : Type} (xs : List α) (h : xs.Nodup)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, x=y) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x tail =>
    cases tail with
    | nil => simp
    | cons y rest =>
      have he : x=y := unique x (List.mem_cons_self ..) y
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact False.elim ((List.nodup_cons.mp h).1 (he ▸ List.mem_cons_self ..))

def additiveKey (w : Nat × Nat) := w.1+w.2

/-- For fixed sum, each shift allows at most one prime (or other summand). -/
theorem additive_fiber_cap (shifts ps : List Nat) (hp : ps.Nodup) (n : Nat) :
    (fiber additiveKey (productFamily shifts ps) n).length ≤ shifts.length := by
  induction shifts with
  | nil => simp [productFamily,fiber]
  | cons s ss ih =>
    let row := ps.map fun p => (s,p)
    have hr : row.Nodup := nodup_map_of_injective_on (fun p => (s,p)) hp
      (fun _ _ _ _ he => congrArg Prod.snd he)
    have rowcap : (fiber additiveKey row n).length ≤ 1 := by
      apply unique_length _ (List.Pairwise.filter _ hr)
      intro a ha b hb
      obtain ⟨ham,hav⟩ := List.mem_filter.mp ha
      obtain ⟨hbm,hbv⟩ := List.mem_filter.mp hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ham
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hbm
      have he : s+p=n := of_decide_eq_true hav
      have he' : s+q=n := of_decide_eq_true hbv
      exact Prod.ext rfl (by dsimp; omega)
    change ((row ++ productFamily ss ps).filter _).length ≤ ss.length+1
    rw [List.filter_append,List.length_append]
    change (fiber additiveKey row n).length + (fiber additiveKey (productFamily ss ps) n).length ≤ _
    omega

/-- Many bins each admit a long list of different shifts paired with different
prime summands, assuming only the two lists of allowable values and capacity. -/
theorem many_additive_inputs (shifts ps : List Nat) (hs : shifts.Nodup) (hp : ps.Nodup)
    (r k b : Nat) (bounded : ∀ s ∈ shifts, ∀ p ∈ ps, s+p < r)
    (supply : r*k+b*shifts.length < shifts.length*ps.length) :
    ∃ ns : List Nat, ns.Nodup ∧ b < ns.length ∧ ∀ n ∈ ns, n<r ∧
      ∃ ws : List (Nat × Nat), k < ws.length ∧ (ws.map Prod.snd).Nodup ∧
      (ws.map Prod.fst).Nodup ∧ ∀ w ∈ ws, w.1 ∈ shifts ∧ w.2 ∈ ps ∧ w.1+w.2=n := by
  let xs := productFamily shifts ps
  have hlen : xs.length=shifts.length*ps.length := length_productFamily .. 
  have bounds : ∀ w ∈ xs, additiveKey w < r := by
    intro w hw
    obtain ⟨hs',hp'⟩ := mem_productFamily.mp hw
    exact bounded w.1 hs' w.2 hp'
  obtain ⟨ns,hns,hn,hm⟩ := many_large_fibers additiveKey xs r k shifts.length b bounds
    (fun n _ => additive_fiber_cap shifts ps hp n) (by rw [hlen]; exact supply)
  refine ⟨ns,hns,hn,?_⟩
  intro n hmem
  obtain ⟨hnr,heavy⟩ := hm n hmem
  let ws := fiber additiveKey xs n
  have hwuniq : ws.Nodup := List.Pairwise.filter _ (nodup_productFamily hs hp)
  have props (w : Nat × Nat) (hw : w ∈ ws) : w.1 ∈ shifts ∧ w.2 ∈ ps ∧ w.1+w.2=n := by
    obtain ⟨hin,he⟩ := List.mem_filter.mp hw
    obtain ⟨hs',hp'⟩ := mem_productFamily.mp hin
    exact ⟨hs',hp',of_decide_eq_true he⟩
  refine ⟨hnr,ws,heavy,?_,?_,props⟩
  · apply nodup_map_of_injective_on _ hwuniq
    intro a ha b' hb h
    have he := (props a ha).2.2
    have he' := (props b' hb).2.2
    exact Prod.ext (by omega) h
  · apply nodup_map_of_injective_on _ hwuniq
    intro a ha b' hb h
    have he := (props a ha).2.2
    have he' := (props b' hb).2.2
    exact Prod.ext h (by omega)

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.additive_fiber_cap
#print axioms A154258.Multiplicity.Core.many_additive_inputs
