module
prelude
public import ListTripleBridge
public import Init.Data.List.Erase
public import Init.Data.List.Pairwise
public import Init.Omega

@[expose] public section
namespace Erdos41.TernaryFiberForest
open ListTripleBridge

/-- Two different new sites in a common four-sum fiber cannot share any
of their three old vertices. The old children may occur with multiplicity. -/
theorem shared_forces_same {P : Nat → Prop} (b3 : Unique P)
    {c d z : Nat} {u v : List Nat} (hc : P c) (hd : P d)
    (hu : ∀ x ∈ u, P x) (hv : ∀ x ∈ v, P x)
    (lu : u.length = 3) (lv : v.length = 3) (outside : c ∉ v)
    (common : c+u.sum = d+v.sum) (zu : z∈u) (zv : z∈v) : c=d := by
  have left := (List.perm_cons_erase zu).sum_nat
  have right := (List.perm_cons_erase zv).sum_nat
  simp only [List.sum_cons] at left right
  have eq := b3 (c :: u.erase z) (d :: v.erase z)
    (by intro t ht; rcases List.mem_cons.mp ht with rfl | old
        · exact hc
        · exact hu _ (List.mem_of_mem_erase old))
    (by intro t ht; rcases List.mem_cons.mp ht with rfl | old
        · exact hd
        · exact hv _ (List.mem_of_mem_erase old))
    (by simp [List.length_erase_of_mem zu,lu])
    (by simp [List.length_erase_of_mem zv,lv])
    (by simp only [List.sum_cons]; omega)
  have found := eq.mem_iff.mp (List.mem_cons_self : c ∈ c :: u.erase z)
  rcases List.mem_cons.mp found with same | old
  · exact same
  · exact (outside (List.mem_of_mem_erase old)).elim

/-- Flattening all child lists in a common fiber preserves global
distinctness, including between different roots. -/
theorem layer_nodup {P : Nat → Prop} (b3 : Unique P)
    (roots : List Nat) (children : Nat → List Nat) (t : Nat)
    (distinct : roots.Nodup)
    (sites : ∀ c ∈ roots, P c)
    (old : ∀ c ∈ roots, ∀ x ∈ children c, P x)
    (fresh : ∀ c ∈ roots, ∀ d ∈ roots, c ∉ children d)
    (proper : ∀ c ∈ roots, (children c).Nodup)
    (three : ∀ c ∈ roots, (children c).length=3)
    (charge : ∀ c ∈ roots, c+(children c).sum=t) :
    (roots.flatMap children).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨proper,distinct.imp_of_mem ?_⟩
  intro c d hc hd different x hx y hy same
  subst y
  exact different (shared_forces_same b3 (sites c hc) (sites d hd)
    (old c hc) (old d hd) (three c hc) (three d hd) (fresh c hc d hd)
    ((charge c hc).trans (charge d hd).symm) hx hy)

theorem triple_length (roots : List Nat) (children : Nat → List Nat)
    (three : ∀ c ∈ roots, (children c).length=3) :
    (roots.flatMap children).length = 3*roots.length := by
  induction roots with
  | nil => rfl
  | cons c cs ih =>
    have head := three c (by simp)
    have tail := ih (fun x hx => three x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,head,tail]
    omega

noncomputable def frontier (roots : List Nat) (children : Nat → Nat → List Nat) : Nat → List Nat
  | 0 => roots
  | z+1 => (frontier roots children z).flatMap (children z)

/-- A complete common-fiber substitution has exactly 3^h times as many
distinct leaves as roots. Intermediate stages may use different totals. -/
theorem forest {P : Nat → Prop} (b3 : Unique P)
    (roots : List Nat) (children : Nat → Nat → List Nat) (t : Nat → Nat)
    (height : Nat) (distinct : roots.Nodup)
    (layer : ∀ i < height, ∀ c ∈ frontier roots children i,
      P c ∧ (∀ x ∈ children i c, P x) ∧
      (∀ d ∈ frontier roots children i, c ∉ children i d) ∧
      (children i c).Nodup ∧ (children i c).length=3 ∧ c+(children i c).sum=t i) :
    (frontier roots children height).Nodup ∧
      (frontier roots children height).length=3^height*roots.length := by
  induction height with
  | zero => simpa [frontier] using distinct
  | succ h ih =>
    obtain ⟨hd,hl⟩ := ih (fun i hi => layer i (by omega))
    have atH := layer h (by omega)
    constructor
    · exact layer_nodup b3 _ _ _ hd (fun c hc => (atH c hc).1)
        (fun c hc => (atH c hc).2.1) (fun c hc => (atH c hc).2.2.1)
        (fun c hc => (atH c hc).2.2.2.1) (fun c hc => (atH c hc).2.2.2.2.1)
        (fun c hc => (atH c hc).2.2.2.2.2)
    · rw [frontier,triple_length _ _ (fun c hc => (atH c hc).2.2.2.2.1),hl,Nat.pow_succ]
      simp [Nat.mul_left_comm,Nat.mul_comm]

end Erdos41.TernaryFiberForest
#print axioms Erdos41.TernaryFiberForest.shared_forces_same
#print axioms Erdos41.TernaryFiberForest.layer_nodup
#print axioms Erdos41.TernaryFiberForest.forest
