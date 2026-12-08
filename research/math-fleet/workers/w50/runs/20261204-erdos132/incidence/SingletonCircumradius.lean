import SingletonCircleCubes
import Mathlib.Tactic

namespace Erdos132.CircleCubes

private theorem polar (p q : XY) : 2*dot p q=normSq p+normSq q-dSq p q := by
  simp only [normSq,dot,dSq]
  ring

private theorem gram_zero (p q r : XY) :
    (2*normSq p)*(2*normSq q)*(2*normSq r)+2*(2*dot p q)*(2*dot p r)*(2*dot q r)-
    (2*normSq p)*(2*dot q r)^2-(2*normSq q)*(2*dot p r)^2-(2*normSq r)*(2*dot p q)^2=0 := by
  simp only [normSq,dot]
  ring

theorem radius_identity {p q r : XY} {d a b c : ℝ}
    (hp : normSq p=d) (hq : normSq q=d) (hr : normSq r=d)
    (ha : dSq p q=a) (hb : dSq p r=b) (hc : dSq q r=c) :
    d*(2*(a*b+b*c+c*a)-a^2-b^2-c^2)=a*b*c := by
  have h := gram_zero p q r
  rw [polar p q,polar p r,polar q r,hp,hq,hr,ha,hb,hc] at h
  linear_combination h/2

theorem dSq_ne_zero {p q : XY} (different : p≠q) : dSq p q≠0 := by
  intro e
  unfold dSq at e
  have a : (p.1-q.1)^2=0 := by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  have b : (p.2-q.2)^2=0 := by linarith
  apply different
  exact Prod.ext (sub_eq_zero.mp (by simpa using a)) (sub_eq_zero.mp (by simpa using b))

/-- The radius of a measured circle belongs to the frozen subfield as soon as the
three nonzero squared chord lengths do. -/
theorem radius_in_field (F : Subfield ℝ) {d a b c : ℝ}
    (ha : a∈F) (hb : b∈F) (hc : c∈F)
    (na : a≠0) (nb : b≠0) (nc : c≠0)
    (relation : d*(2*(a*b+b*c+c*a)-a^2-b^2-c^2)=a*b*c) : d∈F := by
  let H := 2*(a*b+b*c+c*a)-a^2-b^2-c^2
  have nm : a*b*c≠0 := mul_ne_zero (mul_ne_zero na nb) nc
  have h0 : H≠0 := by
    intro eq
    change d*H=a*b*c at relation
    rw [eq,mul_zero] at relation
    exact nm relation.symm
  have two_mem : (2 : ℝ) ∈ F := by
    simpa only [one_add_one_eq_two] using F.add_mem F.one_mem F.one_mem
  have hmem : H∈F :=
    F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem two_mem
      (F.add_mem (F.add_mem (F.mul_mem ha hb) (F.mul_mem hb hc)) (F.mul_mem hc ha)))
      (F.pow_mem ha 2)) (F.pow_mem hb 2)) (F.pow_mem hc 2)
  have eq : d=(a*b*c)/H := (eq_div_iff h0).mpr relation
  rw [eq]
  exact F.div_mem (F.mul_mem (F.mul_mem ha hb) hc) hmem

/-- Five distinct neighbours at the moving squared radius already determine that
radius over the field of all the frozen squared lengths. -/
theorem recover_from_five (F : Subfield ℝ) {d : ℝ} (pos : 0<d) (p : Fin 5 ↪ XY)
    (radius : ∀ i, normSq (p i)=d)
    (palette : ∀ i j, dSq (p i) (p j)=d ∨ dSq (p i) (p j)∈F) : d∈F := by
  obtain ⟨i,j,k,ij,ik,jk,a,b,c⟩ := five_neighbours pos p radius
  apply radius_in_field F ((palette i j).resolve_left a) ((palette i k).resolve_left b)
    ((palette j k).resolve_left c) (dSq_ne_zero (fun e => ij (p.injective e)))
    (dSq_ne_zero (fun e => ik (p.injective e))) (dSq_ne_zero (fun e => jk (p.injective e)))
  exact radius_identity (radius i) (radius j) (radius k) rfl rfl rfl

end Erdos132.CircleCubes
#print axioms Erdos132.CircleCubes.radius_identity
#print axioms Erdos132.CircleCubes.recover_from_five
