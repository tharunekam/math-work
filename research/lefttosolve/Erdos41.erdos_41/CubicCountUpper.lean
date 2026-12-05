module

prelude
public import CubicDilationObstruction
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace Erdos41.CubicCountUpper
open CubicLimitBins CubicDilationObstruction

/-- Three consecutive disjoint rank groups of equal size form that many
cubed distinct signed values in a bounded integer interval. -/
theorem three_groups (A : Set ℕ) (B3 : NtupleCondition A 3) (N k : ℕ)
    (enough : 3*k≤(prefix A N).card) : k^3≤4*N+1 := by
  classical
  let s := prefix A N
  let get := s.orderEmbOfFin rfl
  let i₁ (i : Fin k) : Fin s.card := ⟨i.val,by have h := i.isLt; change 3*k≤s.card at enough; omega⟩
  let i₂ (i : Fin k) : Fin s.card := ⟨k+i.val,by have h := i.isLt; change 3*k≤s.card at enough; omega⟩
  let i₃ (i : Fin k) : Fin s.card := ⟨2*k+i.val,by have h := i.isLt; change 3*k≤s.card at enough; omega⟩
  let triple (q : Fin k × Fin k × Fin k) := (get (i₁ q.1),get (i₂ q.2.1),get (i₃ q.2.2))
  let S := Finset.univ.image triple
  have inject : Function.Injective triple := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
    change (get (i₁ x),get (i₂ y),get (i₃ z))=(get (i₁ x'),get (i₂ y'),get (i₃ z')) at e
    simp only [Prod.mk.injEq] at e
    have ex := congrArg Fin.val (get.injective e.1)
    have ey := congrArg Fin.val (get.injective e.2.1)
    have ez := congrArg Fin.val (get.injective e.2.2)
    change x.val=x'.val at ex
    change k+y.val=k+y'.val at ey
    change 2*k+z.val=2*k+z'.val at ez
    have hx := Fin.ext ex
    have hy : y=y' := Fin.ext (by omega)
    have hz : z=z' := Fin.ext (by omega)
    subst x'
    subst y'
    subst z'
    rfl
  have get_member (j : Fin s.card) : get j∈A ∧ 1≤get j ∧ get j≤N :=
    member_prefix.mp (s.orderEmbOfFin_mem rfl j)
  have bounded := signed_triples_symmetric_window B3 S (2*N) (by
    intro q hq
    obtain ⟨⟨x,y,z⟩,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ax,x0,xn⟩ := get_member (i₁ x)
    obtain ⟨ay,y0,yn⟩ := get_member (i₂ y)
    obtain ⟨az,z0,zn⟩ := get_member (i₃ z)
    have xy : get (i₁ x)<get (i₂ y) := get.strictMono (by
      change x.val<k+y.val
      have := x.isLt
      omega)
    have yz : get (i₂ y)<get (i₃ z) := get.strictMono (by
      change k+y.val<2*k+z.val
      have := y.isLt
      omega)
    dsimp only [triple]
    exact ⟨ax,ay,az,xy.le,by omega,by omega,by push_cast; omega,by push_cast; omega⟩)
  have size : S.card=k^3 := by
    unfold S
    rw [Finset.card_image_of_injOn inject.injOn]
    simp [pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [size] at bounded
  omega

theorem six_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (n : ℕ) (positive : 0<n) :
    count A n<6*n := by
  by_contra! large
  have h := three_groups A B3 (n^3) (2*n) (by
    change 3*(2*n)≤count A n
    omega)
  have id : (2*n)^3=8*n^3 := by ring
  rw [id] at h
  have pos : 0<n^3 := Nat.pow_pos positive
  omega

end Erdos41.CubicCountUpper
#print axioms Erdos41.CubicCountUpper.three_groups
#print axioms Erdos41.CubicCountUpper.six_bound
