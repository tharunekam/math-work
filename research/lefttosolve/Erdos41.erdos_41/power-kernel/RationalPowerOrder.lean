module
prelude
public import Init
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.RationalPowerOrder

def BH (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀ z∈u, P z) → (∀ z∈v, P z) →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

def tail (a : Nat → Nat) (m x : Nat) : Prop := ∃ n, m≤n ∧ a n=x

private theorem repeat_bounded (f : Nat → Nat) (M : Nat) (bound : ∀ i, f i<M) :
    ∃ i j, i<j ∧ f i=f j := by
  apply Classical.byContradiction
  intro no
  have nd : ((List.range (M+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro i j lt eq
    exact no ⟨i,j,lt,eq⟩
  have inside : (List.range (M+1)).map f ⊆ List.range M := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bound i)
  have bad := nd.length_le_of_subset inside
  simp at bad
  omega

private theorem supported (P : Nat → Prop) (x y p q : Nat) (hx : P x) (hy : P y) :
    ∀ z∈List.replicate p x ++ List.replicate q y, P z := by
  intro z hz
  rcases List.mem_append.mp hz with left|right
  · exact (List.eq_of_mem_replicate left) ▸ hx
  · exact (List.eq_of_mem_replicate right) ▸ hy

/-- A repeated bounded recurrence defect yields a nontrivial (p+q)-term
collision on every increasing tail. The two inequalities allow either
sign of the integer defect q*a(n+1)-p*a(n). -/
theorem bounded_defect_excludes (a : Nat → Nat) (p q R first : Nat)
    (pp : 0<p)
    (inc : ∀ i j, first≤i → i<j → a i<a j)
    (defect : ∀ i, first≤i →
      p*a i≤q*a (i+1)+R ∧ q*a (i+1)≤p*a i+R) (m : Nat) :
    ¬ BH (p+q) (tail a m) := by
  let index (i : Nat) := first+m+2*i
  let code (i : Nat) := q*a (index i+1)+R-p*a (index i)
  have cap (i : Nat) : code i<2*R+1 := by
    have ok : first≤index i := by dsimp [index]; omega
    have ⟨l,h⟩ := defect (index i) ok
    dsimp [code]
    omega
  obtain ⟨i,j,ij,same⟩ := repeat_bounded code (2*R+1) cap
  let n := index i
  let k := index j
  have n0 : first≤n := by dsimp [n,index]; omega
  have m0 : m≤n := by dsimp [n,index]; omega
  have sep : n+1<k := by dsimp [n,k,index]; omega
  have k0 : first≤k := by omega
  have nd := defect n n0
  have kd := defect k k0
  have eqs : q*a (n+1)+p*a k=q*a (k+1)+p*a n := by
    change q*a (n+1)+R-p*a n=q*a (k+1)+R-p*a k at same
    omega
  intro unique
  let left := List.replicate q (a (n+1)) ++ List.replicate p (a k)
  let right := List.replicate q (a (k+1)) ++ List.replicate p (a n)
  have pn (u : Nat) (hu : m≤u) : tail a m (a u) := ⟨u,hu,rfl⟩
  have pr := unique left right (supported _ _ _ _ _ (pn _ (by omega)) (pn _ (by omega)))
    (supported _ _ _ _ _ (pn _ (by omega)) (pn _ m0))
    (by simp [left,Nat.add_comm]) (by simp [right,Nat.add_comm])
    (by simpa only [List.sum_append,List.sum_replicate_nat,left,right] using eqs)
  have inR : a n∈right := by
    apply List.mem_append.mpr
    right
    exact List.mem_replicate.mpr ⟨by omega,rfl⟩
  have inL := pr.mem_iff.mpr inR
  have n1 : a n<a (n+1) := inc n (n+1) n0 (by omega)
  have nk : a n<a k := inc n k n0 (by omega)
  rcases List.mem_append.mp inL with bad|bad
  · have := List.eq_of_mem_replicate bad; omega
  · have := List.eq_of_mem_replicate bad; omega

end Erdos41.RationalPowerOrder
#print axioms Erdos41.RationalPowerOrder.bounded_defect_excludes
