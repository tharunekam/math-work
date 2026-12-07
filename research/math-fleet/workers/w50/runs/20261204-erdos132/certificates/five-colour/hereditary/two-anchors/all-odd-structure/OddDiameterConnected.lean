import OddDiameterPartition
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace Erdos132.OddDiameterConnected
open Finset SimpleGraph OddDiameterPartition
open Erdos132.CircleIncidence (Plane)
open PinnedIncidences (neighbors deg)
open DiameterMatchingCrossings (side separate)
open scoped Classical

def graph (A : Finset Plane) (D : ℝ) : SimpleGraph ↥A where
  Adj x y := x≠y ∧ dist (x:Plane) (y:Plane)=D
  symm := ⟨fun _ _ h => ⟨h.1.symm,(dist_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem adj_iff {A : Finset Plane} {D : ℝ} (x y : ↥A) :
    (graph A D).Adj x y ↔ y.val∈neighbors A x.val D := by
  constructor
  · rintro ⟨ne,eq⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),y.property⟩,eq⟩
  · intro h
    obtain ⟨old,eq⟩ := mem_filter.mp h
    exact ⟨fun e => (mem_erase.mp old).1 (congrArg Subtype.val e.symm),eq⟩

private def neighbourEquiv {A : Finset Plane} {D : ℝ} (x : ↥A) :
    (graph A D).neighborSet x ≃ ↥(neighbors A x.val D) where
  toFun y := ⟨y.val.val,(adj_iff x y.val).mp y.property⟩
  invFun t := by
    have inside : t.val∈A := (mem_erase.mp (mem_filter.mp t.property).1).2
    exact ⟨⟨t.val,inside⟩,(adj_iff x ⟨t.val,inside⟩).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem is_cycles {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) : (graph A D).IsCycles := by
  intro x _
  calc
    ((graph A D).neighborSet x).ncard = Nat.card ((graph A D).neighborSet x) := rfl
    _ = Nat.card ↥(neighbors A x.val D) := Nat.card_congr (neighbourEquiv x)
    _ = deg A x.val D := by simp [Nat.card_eq_fintype_card,deg]
    _ = 2 := all_two hm size upper dense x.val x.property

private theorem small_color_class {m : Nat} {A : Finset Plane} {D : ℝ} (dense : Dense m A D)
    (S : Finset ↥A) (indep : ∀ x∈S,∀ y∈S, ¬(graph A D).Adj x y) : S.card≤m := by
  let B := S.image Subtype.val
  have sub : B⊆A := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact j.property
  have free : Independent B D := by
    intro x hx y hy xy d
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact indep i hi j hj ⟨fun e => xy (congrArg Subtype.val e),d⟩
  have bound := dense B sub free
  simpa [B,card_image_of_injective _ Subtype.val_injective] using bound

private theorem neighbour {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) (x : ↥A) :
    ∃ y : ↥A, (graph A D).Adj x y := by
  obtain ⟨y,hy,ne,d⟩ := positive hm size upper dense x.val x.property
  exact ⟨⟨y,hy⟩,fun e => ne (congrArg Subtype.val e),d⟩

/-- Two nonempty graph parts with no edge between them each contain an edge,
since every vertex has degree two. The line of either edge two-colours all
edges in the opposite part. This would two-colour the entire odd graph. -/
theorem reachable {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) (u v : ↥A) :
    (graph A D).Reachable u v := by
  classical
  let G := graph A D
  let inU := fun x : ↥A => G.Reachable u x
  by_contra absent
  have hu : inU u := SimpleGraph.Reachable.refl _
  have hv : ¬inU v := absent
  obtain ⟨a,ua⟩ := neighbour hm size upper dense u
  obtain ⟨b,vb⟩ := neighbour hm size upper dense v
  have congrU {x y : ↥A} (xy : G.Adj x y) : inU x ↔ inU y :=
    ⟨fun h => h.trans xy.reachable,fun h => h.trans xy.symm.reachable⟩
  have ha : inU a := (congrU ua).mp hu
  have hb : ¬inU b := fun h => hv ((congrU vb).mpr h)
  let shade (s t x : ↥A) := decide (0<side s.val t.val x.val)
  let colour (x : ↥A) := if inU x then shade v b x else shade u a x
  have apart {x y : ↥A} (hx : inU x) (hy : ¬inU y) : x.val≠y.val :=
    fun e => hy (Subtype.ext e ▸ hx)
  have cross {s t x y : ↥A} (st : G.Adj s t) (xy : G.Adj x y)
      (xs : x.val≠s.val) (xt : x.val≠t.val) (ys : y.val≠s.val) (yt : y.val≠t.val) :
      shade s t x≠shade s t y := by
    have bad := separate s.property t.property x.property y.property st.2 xy.2 xs xt ys yt upper
    rcases mul_neg_iff.mp bad with ⟨a',b'⟩ | ⟨a',b'⟩
    all_goals first | exact by simp [shade,a',not_lt_of_ge b'.le] | exact by simp [shade,b',not_lt_of_ge a'.le]
  have rule {x y : ↥A} (xy : G.Adj x y) : colour x≠colour y := by
    by_cases ux : inU x
    · have uy := (congrU xy).mp ux
      simpa [colour,ux,uy] using cross vb xy (apart ux hv) (apart ux hb) (apart uy hv) (apart uy hb)
    · have uy : ¬inU y := fun h => ux ((congrU xy).mpr h)
      simpa [colour,ux,uy] using cross ua xy (apart hu ux).symm (apart ha ux).symm (apart hu uy).symm (apart ha uy).symm
  let B (b : Bool) := univ.filter (fun x : ↥A => colour x=b)
  have each (z : Bool) : (B z).card≤m := small_color_class dense _ (by
    intro x hx y hy xy
    exact rule xy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have dis : Disjoint (B true) (B false) := by
    apply disjoint_left.mpr
    intro x ht hf
    have h := (mem_filter.mp ht).2.symm.trans (mem_filter.mp hf).2
    exact Bool.noConfusion h
  have all : B true ∪ B false=univ := by
    ext x
    cases e : colour x <;> simp [B,e]
  have eq := card_union_of_disjoint dis
  rw [all,card_univ,Fintype.card_coe,size] at eq
  have p := each true
  have q := each false
  omega

theorem spanning_cycle {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ} (size : A.card=2*m+1)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) :
    ∃ v : ↥A, ∃ p : (graph A D).Walk v v, p.IsHamiltonianCycle := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<A.card)
  let u : ↥A := ⟨v,hv⟩
  let G := graph A D
  let comp := G.connectedComponentMk u
  obtain ⟨n,hun⟩ := neighbour hm size upper dense u
  obtain ⟨p,cycle,cover⟩ := (is_cycles hm size upper dense).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c:=comp) (v:=u) (by rfl) ⟨n,hun⟩
  have all (x : ↥A) : x∈p.support := by
    apply p.mem_verts_toSubgraph.mp
    rw [cover]
    exact Quot.sound (reachable hm size upper dense x u)
  have tail (x : ↥A) : x∈p.tail.support := by
    by_cases xu : x=u
    · simpa [xu] using p.tail.end_mem_support
    · have h := all x
      rw [←SimpleGraph.Walk.cons_support_tail cycle.not_nil] at h
      exact (List.mem_cons.mp h).resolve_left xu
  exact ⟨u,p,⟨cycle,cycle.isPath_tail.isHamiltonian_of_mem tail⟩⟩

end Erdos132.OddDiameterConnected
#print axioms Erdos132.OddDiameterConnected.is_cycles
#print axioms Erdos132.OddDiameterConnected.reachable
#print axioms Erdos132.OddDiameterConnected.spanning_cycle
