module
prelude
public import RationalDefectOrders

@[expose] public section
namespace Erdos41.UnboundedDefectOrders
open RationalPowerOrder RationalDefectPowers

private theorem restrict (P Q : Nat → Prop) (h : Nat) (bh : BH h Q) (include_ : ∀ x,P x → Q x) : BH h P := by
  intro l r ls rs ll rl eq
  exact bh l r (fun x hx => include_ x (ls x hx)) (fun x hx => include_ x (rs x hx)) ll rl eq

theorem shift (h first : Nat) (a : Nat → Nat) :
    (∃ m,BH h (tail (fun i => a (first+i)) m)) ↔ ∃ m,BH h (tail a m) := by
  constructor
  · rintro ⟨m,p⟩
    refine ⟨first+m,restrict _ _ _ p ?_⟩
    rintro x ⟨n,hn,eq⟩
    refine ⟨n-first,by omega,?_⟩
    have join : first+(n-first)=n := by omega
    change a (first+(n-first))=x
    rw [join]
    exact eq
  · rintro ⟨m,p⟩
    refine ⟨m,restrict _ _ _ p ?_⟩
    rintro x ⟨n,hn,eq⟩
    exact ⟨first+n,by omega,eq⟩

private def prefixBound (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (prefixBound a i) (a i)

private theorem in_prefix (a : Nat → Nat) (i n : Nat) (lt : i<n) : a i≤prefixBound a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i; exact Nat.le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

theorem classification (p q T first h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (ds : Defect p q T first a) (unbounded : ∀ M,∃ n,M≤a n) :
    (∃ m,BH h (tail a m)) ↔ h<p+q := by
  obtain ⟨N,large⟩:=unbounded (max T (prefixBound a first)+1)
  have nFirst : first≤N := by
    by_cases enough : first≤N
    · exact enough
    · have le:=in_prefix a N first (by omega)
      have bound:=Nat.le_max_right T (prefixBound a first)
      omega
  have escape : T<a N := Nat.lt_of_le_of_lt (Nat.le_max_left ..) large
  let b (i : Nat) := a (N+i)
  have defects : Defect p q T 0 b := by
    intro i _
    exact ds (N+i) (by omega)
  have high : T<b 0 := by simpa [b] using escape
  exact (shift h N a).symm.trans (RationalDefectOrders.classification p q T h b hq hp co defects high)

end Erdos41.UnboundedDefectOrders
#print axioms Erdos41.UnboundedDefectOrders.shift
#print axioms Erdos41.UnboundedDefectOrders.classification
