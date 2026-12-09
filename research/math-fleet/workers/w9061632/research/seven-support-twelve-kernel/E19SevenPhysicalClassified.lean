import E19OrbitAll
import E19SevenGeometryAt
import E19SevenPhysicalTransport

namespace E19TwelveOrbit
open E19Seven E19SupportCapacity

/-- A direct color certificate and point isomorphism for every geometric
seven-line configuration with a distinguished missing point and a six-clique. -/
theorem physical_classified (inc : Nat → Nat → Bool) (on : Nat → Bool) (hole : Fin 13)
    (vacant : addSeventh (signature inc) on hole.val = 0) :
    let ps := (List.range 13).erase hole.val
    (∀ i j : Nat, i<j → j<6 → ∃ p∈ps, inc i p=true ∧ inc j p=true) →
    (∀ i j : Nat, i<j → j<6 → ∀ x∈ps, ∀ y∈ps,
       inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y) →
    (∀ i : Fin 6, ∀ x∈ps, ∀ y∈ps,
       on x=true → on y=true → inc i.val x=true → inc i.val y=true → x=y) →
    (∀ p∈ps, signature inc p=0 → on p=true) →
    (∀ i : Fin 6, 3≤ps.countP (inc i.val) ∧ ps.countP (inc i.val)≤5) →
    (3≤ps.countP on ∧ ps.countP on≤5) →
    ((earlierSizes ps inc).map cost).sum + cost (ps.countP on)≤23 →
    ∃ (rows : List Nat) (paint : Nat) (order : List Nat) (f g : Fin 13 → Fin 13),
      E19Packed.good 12 (rows,paint) = true ∧ order.Perm (List.range 7) ∧
      (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) ∧
      ∀ i : Fin 7, ∀ p : Fin 13,
        (if i.val < 6 then inc i.val p.val else on p.val) = true ↔
          (order.map (fun j => rows[j]!))[i.val]!.testBit (f p).val = true := by
  intro ps meet linear cross full sizes last budget
  have member : hole.val ∈ List.range 13 := List.mem_range.mpr hole.isLt
  have decompose : (List.range 13).Perm (hole.val :: ps) := List.perm_cons_erase member
  have nd : (hole.val :: ps).Nodup := decompose.nodup_iff.mp List.nodup_range
  have count : ps.length = 12 := by
    have eq := decompose.length_eq
    simp only [List.length_range,List.length_cons] at eq
    omega
  obtain ⟨cols,visited,seen⟩ := registered_geometry_visited_at ps inc on
    (List.nodup_cons.mp nd).2 (by omega) meet linear cross full sizes last budget
  rw [count] at visited
  exact physical_transport inc on hole vacant cols (all_rank_seven visited) seen

#print axioms physical_classified
end E19TwelveOrbit
