module
prelude
public import Init
public import Init.Data.List.Nat.Range

@[expose] public section
namespace Erdos41.FinitePriceLattice

def check (N p q u v : Nat) : Bool :=
  (List.range N).all (fun j=>decide (u*(j+1)^3≤v*(p*(j+1)^3/q+1)))

def anchors (N p q : Nat) : List Nat :=
  ((List.range N).map (fun j=>j+1)).filter (fun i=>decide ((p*i^3)%q=0))

theorem next (N p q u v i a : Nat) (hq : 0<q) (pos : 1≤i) (cap : i≤N)
    (verified : check N p q u v=true) (over : p*i^3<q*a) : u*i^3≤v*a := by
  have hj : i-1∈List.range N := List.mem_range.mpr (by omega)
  have t:=List.all_eq_true.mp verified (i-1) hj
  have fixed : i-1+1=i := by omega
  simp only [fixed,decide_eq_true_eq] at t
  have improve : p*i^3/q<a := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [Nat.mul_comm a q] using over)
  exact Nat.le_trans t (Nat.mul_le_mul_left v improve)

theorem equality (N p q i a : Nat) (hq : 0<q) (pos : 1≤i) (cap : i≤N)
    (same : q*a=p*i^3) : i∈anchors N p q ∧ a=p*i^3/q := by
  constructor
  · apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    simp only [←same,Nat.mul_mod_right,decide_true]
  · rw [←same,Nat.mul_div_cancel_left _ hq]

/-- A verified finite table splits any row above the previous strict
lower bound into its exact equality anchors or the next price level. -/
theorem dichotomy (N p q u v : Nat) (hq : 0<q) (row : Nat → Nat)
    (verified : check N p q u v=true)
    (lower : ∃i,1≤i ∧ i≤N ∧ p*i^3≤q*row i) :
    ((∀i,1≤i → i≤N → q*row i≤p*i^3) ∧
      ∃i,i∈anchors N p q ∧ row i=p*i^3/q) ∨
      ∃i,1≤i ∧ i≤N ∧ u*i^3≤v*row i := by
  by_cases large : ∃i,1≤i ∧ i≤N ∧ p*i^3<q*row i
  · obtain ⟨i,pos,cap,over⟩:=large
    exact Or.inr ⟨i,pos,cap,next N p q u v i (row i) hq pos cap verified over⟩
  · have upper (i : Nat) (pos : 1≤i) (cap : i≤N) : q*row i≤p*i^3 :=
      Nat.le_of_not_gt (fun h=>large ⟨i,pos,cap,h⟩)
    obtain ⟨i,pos,cap,bottom⟩:=lower
    have same:=Nat.le_antisymm (upper i pos cap) bottom
    exact Or.inl ⟨upper,i,equality N p q i (row i) hq pos cap same⟩

theorem at_2194 : anchors 16 2194 3375=[15] ∧ check 16 2194 3375 223 343=true := by decide +kernel
theorem at_223 : anchors 16 223 343=[7,14] ∧ check 16 223 343 2663 4096=true := by decide +kernel

end Erdos41.FinitePriceLattice
#print axioms Erdos41.FinitePriceLattice.dichotomy
#print axioms Erdos41.FinitePriceLattice.at_2194
#print axioms Erdos41.FinitePriceLattice.at_223
