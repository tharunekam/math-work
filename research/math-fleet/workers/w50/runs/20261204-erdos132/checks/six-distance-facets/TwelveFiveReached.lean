import TwelveFiveSpokes

namespace Erdos132.TwelveFiveMeasurement

open Erdos132.TwelveFiveTables (Bank Evidence Certified State atDepth empty pair_allowed extend_present link_member get)
open Erdos132.SixPinRules (spoke pack5)
open Erdos132.SevenPinGeometry (pack5_read)

def newHues {A} (q : Measurement A) (e : Equiv.Perm (Fin 5)) (j : Nat) : List Nat :=
  (List.range j).map fun i=>(q.label (outside (e (Fin.ofNat 5 i))) (outside (e (Fin.ofNat 5 j)))).val

def prefix {A} {b : Bank} (q : Measurement A) (e : Equiv.Perm (Fin 5))
    (index : Fin 5 → Fin b.stars.size) : Nat → State
  | 0=>empty
  | n+1=>(prefix q e index n).extend (index (Fin.ofNat 5 n)) (pack5 (newHues q e n))

theorem prefix_vertices {A} {b : Bank} (q : Measurement A) (e : Equiv.Perm (Fin 5))
    (index : Fin 5 → Fin b.stars.size) (n : Nat) :
    (prefix q e index n).vertices=(List.range n).map (fun i=>(index (Fin.ofNat 5 i)).val) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefix,State.extend,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem prefix_joins {A} {b : Bank} (q : Measurement A) (e : Equiv.Perm (Fin 5))
    (index : Fin 5 → Fin b.stars.size) (n : Nat) :
    (prefix q e index n).joins=(List.range n).map (fun i=>pack5 (newHues q e i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefix,State.extend,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem range_slot {n i : Nat} (small : i<n) (f : Nat → Nat) :
    ((List.range n).map f)[i]?=some (f i) := by
  have key : (List.range n)[i]?=some i := by
    rw [getElem?_eq_getElem (by simpa using small)]
    simp
  simp only [List.getElem?_map,key,Option.map_some]

private theorem ofNat_lt {i j : Nat} (ij : i<j) (small : j<5) :
    Fin.ofNat 5 i<Fin.ofNat 5 j := by
  change i%5<j%5
  simpa only [Nat.mod_eq_of_lt (ij.trans small),Nat.mod_eq_of_lt small] using ij

theorem reached {A} (q : Measurement A) (E : Evidence) (cert : Certified E) (formed : Form q E.bank.base)
    (e : Equiv.Perm (Fin 5)) (index : Fin 5 → Fin E.bank.stars.size) (incr : StrictMono index)
    (listed : ∀j,E.bank.stars[index j]=code q (e j)) (n : Nat) (small : n≤5) :
    prefix q e index n∈atDepth E.bank n := by
  induction n with
  | zero => simp [prefix,atDepth]
  | succ n ih =>
    have tiny : n<5 := by omega
    let j:=Fin.ofNat 5 n
    apply extend_present (ih (by omega)) (index j).isLt
    · intro i member
      rw [prefix_vertices] at member
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp member
      exact incr (ofNat_lt (List.mem_range.mp hu) tiny)
    · rw [prefix_vertices]
      apply link_member E.bank (index j) _ _ (by simp [newHues])
      intro k lhs rhs
      have kSmall : k<n := by simpa using lhs
      let i:=Fin.ofNat 5 k
      have forward : i<j := ofNat_lt kSmall tiny
      let h:=q.label (outside (e i)) (outside (e j))
      have read (u : Fin 5) : (E.bank.stars[(index u).val]?).getD 0=code q (e u) := by
        rw [getElem?_eq_getElem (index u).isLt]
        exact listed u
      have allowed:=pair_allowed E cert.all cert.pairs cert.rejected (incr forward) (index j).isLt h.isLt
        (pair_model q E.bank formed (e i) (e j) (e.injective.ne (ne_of_lt forward))
          (index i) (index j) (read i) (read j))
      simp only [newHues,List.getElem_map,List.getElem_range]
      exact ⟨h.isLt,allowed⟩

end Erdos132.TwelveFiveMeasurement
#print axioms Erdos132.TwelveFiveMeasurement.prefix_vertices
#print axioms Erdos132.TwelveFiveMeasurement.prefix_joins
#print axioms Erdos132.TwelveFiveMeasurement.reached
