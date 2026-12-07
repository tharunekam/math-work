import PhysicalGraphBits
import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise

namespace Erdos132.PhysicalGraphOccurrence
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphBits

/-- A list of distinct sites inside the same ten-point set whose actual edge
predicate agrees on every ordered pair with the encoded finite graph. -/
structure Labelling (E : Fin 10→Fin 10→Bool) (n : Nat) (g : Graph) where
  size : g.size=n
  point : Nat→Fin 10
  one : ∀i<n,∀j<n,point i=point j→i=j
  edge : ∀i<n,∀j<n,adjacent g i j=E (point i) (point j)

def Occurs (E : Fin 10→Fin 10→Bool) (n : Nat) (g : Graph) := Nonempty (Labelling E n g)

theorem extendable {E : Fin 10→Fin 10→Bool} (sym : ∀i j,E i j=E j i)
    (ir : ∀i,E i i=false) {n : Nat} (small : n<10) {g : Graph}
    (bounded : ∀i<g.size,g[i]!<2^g.size) (body : Occurs E n g) :
    ∃k, k<2^n ∧ Occurs E (n+1) (extend g k) := by
  classical
  obtain ⟨L⟩ := body
  let seen := (List.range n).map L.point
  have unused : ∃w : Fin 10,w∉seen := Classical.byContradiction fun absent => by
    have into : List.finRange 10 ⊆ seen := by
      intro w _
      exact Classical.byContradiction fun missing => absent ⟨w,missing⟩
    have bound := (List.nodup_finRange 10).length_le_of_subset into
    simp [seen] at bound
    omega
  obtain ⟨newPoint,fresh⟩ := unused
  have distinct (i : Nat) (hi : i<n) : L.point i≠newPoint := by
    intro eq
    exact fresh (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq⟩)
  let f : Nat→Bool := fun i => E (L.point i) newPoint
  let k := pack n f
  have kn : k<2^n := pack_lt _ _
  let q : Nat→Fin 10 := fun j => if j=n then newPoint else L.point j
  refine ⟨k,kn,⟨⟨by rw [extend_size,L.size],q,?_,?_⟩⟩⟩
  · intro i hi j hj eq
    by_cases ii : i=n <;> by_cases jj : j=n
    · exact ii.trans jj.symm
    · subst i
      have h := distinct j (by omega)
      exact (h (by simpa [q,jj] using eq.symm)).elim
    · subst j
      have h := distinct i (by omega)
      exact (h (by simpa [q,ii] using eq)).elim
    · exact L.one i (by omega) j (by omega) (by simpa [q,ii,jj] using eq)
  · intro i hi j hj
    by_cases ii : i=n <;> by_cases jj : j=n
    · subst i
      subst j
      have last : adjacent (extend g k) n n=k.testBit n := by simpa [L.size] using new_old g k n
      simpa [q,ir,Nat.testBit_lt_two_pow kn] using last
    · subst i
      have last : adjacent (extend g k) n j=k.testBit j := by simpa [L.size] using new_old g k j
      rw [last,pack_bit f (by omega)]
      simp [f,q,jj,sym (L.point j) newPoint]
    · subst j
      have inRange : i<g.size := by rw [L.size]; omega
      have right := old_new k inRange (bounded i inRange)
      rw [L.size] at right
      rw [right,pack_bit f (by omega)]
      simp [f,q,ii]
    · have old := old_old k (i:=i) (j:=j) (by rw [L.size]; omega) (by rw [L.size]; omega)
      rw [old,L.edge i (by omega) j (by omega)]
      simp [q,ii,jj]

private theorem erase_loop_length (xs seen : List Nat) :
    (List.eraseDupsBy.loop (· == ·) xs seen).length≤xs.length+seen.length := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a xs ih =>
    cases h : seen.any (fun b => a==b)
    · have hs := ih (a::seen)
      simp only [List.length_cons] at hs ⊢
      simpa [List.eraseDupsBy.loop,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs
    · have hs := ih seen
      simp [List.eraseDupsBy.loop,h] <;> omega

private theorem erase_loop_full (xs seen : List Nat)
    (full : (List.eraseDupsBy.loop (· == ·) xs seen).length=xs.length+seen.length) :
    xs.Nodup ∧ ∀b∈xs,b∉seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    cases h : seen.any (fun b => a==b)
    · have rest : (List.eraseDupsBy.loop (· == ·) xs (a::seen)).length=xs.length+(a::seen).length := by
        simpa [List.eraseDupsBy.loop,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using full
      obtain ⟨nodup,disj⟩ := ih (a::seen) rest
      have anew : a∉seen := fun mem => List.any_eq_false.mp h a mem (by simp)
      refine ⟨List.nodup_cons.mpr ⟨fun ha => disj a ha (by simp),nodup⟩,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact anew
      · exact fun mem => disj b hb (List.mem_cons_of_mem _ mem)
    · have bound := erase_loop_length xs seen
      simp [List.eraseDupsBy.loop,h] at full
      omega

theorem nodup_of_full (xs : List Nat) (h : xs.eraseDups.length=xs.length) : xs.Nodup :=
  (erase_loop_full xs [] (by simpa [List.eraseDups,List.eraseDupsBy] using h)).1

theorem relabel {E : Fin 10→Fin 10→Bool} {n : Nat} {g dest : Graph}
    (body : Occurs E n g) (destSize : dest.size=n) (pr : List Nat)
    (length : pr.length=n) (unique : pr.eraseDups.length=n)
    (inside : ∀i∈pr,i<n)
    (same : ∀i<n,∀j<n,adjacent g pr[i]! pr[j]! = adjacent dest i j) : Occurs E n dest := by
  obtain ⟨L⟩ := body
  have nodup := nodup_of_full pr (unique.trans length.symm)
  have at_mem (i : Nat) (hi : i<n) : pr[i]!∈pr := by
    have bound : i<pr.length := by omega
    rw [getElem!_pos pr i bound]
    exact List.getElem_mem _
  let q : Nat→Fin 10 := fun i => L.point pr[i]!
  refine ⟨⟨destSize,q,?_,?_⟩⟩
  · intro i hi j hj eq
    have eq' := L.one _ (inside _ (at_mem i hi)) _ (inside _ (at_mem j hj)) eq
    have ib : i<pr.length := by omega
    have jb : j<pr.length := by omega
    exact (List.getElem!_inj ib jb nodup).mp eq'
  · intro i hi j hj
    exact (same i hi j hj).symm.trans (L.edge _ (inside _ (at_mem i hi)) _ (inside _ (at_mem j hj)))

end Erdos132.PhysicalGraphOccurrence
#print axioms Erdos132.PhysicalGraphOccurrence.extendable
#print axioms Erdos132.PhysicalGraphOccurrence.nodup_of_full
#print axioms Erdos132.PhysicalGraphOccurrence.relabel
