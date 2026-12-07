prelude
import RamseyUniversalityPacking

namespace Erdos77Universality

/-- Convert an ordered-list certificate to every distinct unordered pair for
a symmetric edge coloring. -/
theorem mono_all_edges {V : Type} {R : V → V → Bool} (sym : ∀ x y, R x y=R y x)
    {c S L} (h : Mono R c S L) {x y} (hx : x∈L) (hy : y∈L) (hne : x≠y) : R x y=c := by
  let P (a b : V) := a≠b → R a b=c
  have fwd : L.Pairwise P := by
    apply h.pairs.imp
    intro _ _ q _
    exact q
  have bwd : L.Pairwise (flip P) := by
    apply h.pairs.imp
    intro a b q _
    exact (sym b a).trans q
  exact List.Pairwise.forall_of_forall_of_flip (R:=P) (fun _ _ ne => False.elim (ne rfl)) fwd bwd hx hy hne

/-- A growing template fits with base-two loss at most 2*(h+1)*b² bits, where
b=floor(log₂ k)+1 and k bounds both colors' largest homogeneous sets. -/
theorem growing_threshold (h b : Nat) (width : h≤2^b) :
    (h*(2^b)^h)^(b*2)≤2^((b+b*h)*(b*2)) := by
  have base : h*(2^b)^h≤2^(b+b*h) := by
    rw [Nat.pow_add 2 b (b*h),Nat.pow_mul]
    exact Nat.mul_le_mul_right _ width
  simpa only [Nat.pow_mul] using Nat.pow_le_pow_left base (b*2)

/-- With N host vertices and the classical exponential lower size, at least
half of all vertices are available for any requested family of h-patterns
satisfying the stated finite scale. In particular h may grow with k. -/
theorem pack_growing {V : Type} (R : V → V → Bool) (k h q : Nat) (kp : 0<k) (hp : 0<h)
    (width : h≤k+1) (H : Fin q → Fin h → Fin h → Bool) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k)
    (scale : ((k.log2+1)+(k.log2+1)*h)*((k.log2+1)*2)<(k-2)/2)
    (order : 2^((k-2)/2)≤S.length) (space : 2*(h*(q-1))≤S.length) :
    ∃ e : Fin q → Fin h → V, (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧ (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      ∀ j u v, u.val<v.val → R (e j u) (e j v)=H j u v := by
  let b := k.log2+1
  let C := 2^b
  have bound : k<C := (Nat.log2_lt (Nat.ne_of_gt kp)).mp (Nat.lt_succ_self _)
  have hw : h≤C := Nat.le_trans width bound
  have gap : k*k<2^(b*2) := by
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt bound bound
  have capB := growing_threshold h b hw
  have ex := Nat.pow_le_pow_right (by decide : 0<2) scale
  rw [Nat.pow_succ] at ex
  have bits : 2^((b+b*h)*(b*2))*2≤S.length := Nat.le_trans ex order
  exact disjoint_patterns R k C (b*2) hp (Nat.pow_pos (by decide)) bound hw gap q H S uniq cap
    (by change (h*(2^b)^h)^(b*2)+h*(q-1)≤S.length; omega)

end Erdos77Universality
#print axioms Erdos77Universality.mono_all_edges
#print axioms Erdos77Universality.growing_threshold
#print axioms Erdos77Universality.pack_growing
