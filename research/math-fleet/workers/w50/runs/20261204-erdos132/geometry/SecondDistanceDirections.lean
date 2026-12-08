import PlanarGram
import OMAStatements.S_erdos_132

namespace Erdos132.SecondDirection

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- Twice the squared distance to the midpoint is the sum of the two
endpoint squares minus twice the half-length squared. -/
theorem midpoint_identity (p x y z : Plane)
    (mx : x 0+y 0=2*p 0) (my : x 1+y 1=2*p 1) :
    sqDist z x+sqDist z y=2*sqDist z p+2*sqDist p x := by
  have ex : y 0=2*p 0-x 0 := by linarith only [mx]
  have ey : y 1=2*p 1-x 1 := by linarith only [my]
  simp only [sqDist_coords,ex,ey]
  ring

theorem double_square (p x y : Plane)
    (mx : x 0+y 0=2*p 0) (my : x 1+y 1=2*p 1) :
    sqDist x y=4*sqDist p x := by
  have ex : y 0=2*p 0-x 0 := by linarith only [mx]
  have ey : y 1=2*p 1-x 1 := by linarith only [my]
  simp only [sqDist_coords,ex,ey]
  ring

theorem fourth_site_impossible {q a b r : ℝ}
    (qpos : 0<q) (apos : 0<a) (bpos : 0<b) (rpos : 0<r)
    (ac : a≤q ∨ a=4*q) (bc : b≤q ∨ b=4*q) (rc : r≤q ∨ r=4*q)
    (mid : a+b=2*r+2*q) : False := by
  rcases ac with ha|ha <;> rcases bc with hb|hb <;> rcases rc with hr|hr <;>
    linarith only [qpos,apos,bpos,rpos,ha,hb,hr,mid]

/-- The second-largest distance cannot be the step of three equally spaced
sites. Only the existence of four distinct sites and a single larger level is used. -/
theorem no_opposite (A : Finset Plane) (large : 4≤A.card) {q Q : ℝ} (qpos : 0<q)
    (top : ∀ x∈A, ∀ y∈A, sqDist x y≤q ∨ sqDist x y=Q)
    {p x y : Plane} (hp : p∈A) (hx : x∈A) (hy : y∈A) (step : sqDist p x=q)
    (mx : x 0+y 0=2*p 0) (my : x 1+y 1=2*p 1) : False := by
  classical
  have dbl := double_square p x y mx my
  rw [step] at dbl
  have cap : Q=4*q := by
    rcases top x hx y hy with lo | hi
    · linarith only [qpos,dbl,lo]
    · exact hi.symm.trans dbl
  let T : Finset Plane := {p,x,y}
  have tsize : T.card≤3 := by
    have h₁ := card_insert_le p ({x,y} : Finset Plane)
    have h₂ := card_insert_le x ({y} : Finset Plane)
    rw [card_singleton] at h₂
    change (insert p (insert x {y})).card ≤ 3
    omega
  have witness : ∃ z∈A, z∉T := by
    by_contra! h
    have small := card_le_card (show A⊆T from h)
    omega
  obtain ⟨z,hz,avoid⟩ := witness
  have ne₁ : z ≠ p := fun e => avoid (by simp [T,e])
  have ne₂ : z ≠ x := fun e => avoid (by simp [T,e])
  have ne₃ : z ≠ y := fun e => avoid (by simp [T,e])
  have aa := top z hz x hx
  have bb := top z hz y hy
  have rr := top z hz p hp
  rw [cap] at aa bb rr
  have mid := midpoint_identity p x y z mx my
  rw [step] at mid
  exact fourth_site_impossible qpos (sqDist_pos ne₂) (sqDist_pos ne₃)
    (sqDist_pos ne₁) aa bb rr mid

/-- A frequent edge length supplies three actual neighbours at a common pin.
This is stated with the upstream unordered pair multiplicity. -/
theorem frequent_pin (A : Finset Plane) {d : ℝ} (many : A.card<pairMultiplicity A d) :
    ∃ p∈A, ∃ x∈A, ∃ y∈A, ∃ z∈A, x≠y ∧ x≠z ∧ y≠z ∧
      dist p x=d ∧ dist p y=d ∧ dist p z=d := by
  classical
  let E := A.offDiag.filter fun e => dist e.1 e.2=d
  let N (p : Plane) := A.filter fun x => dist p x=d
  have pin : ∃ p∈A, 2<(N p).card := by
    by_contra! low
    have count : E.card=∑ p∈A, (E.filter (fun e => e.1=p)).card :=
      card_eq_sum_card_fiberwise (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
    have bound (p : Plane) (hp : p∈A) : (E.filter (fun e => e.1=p)).card≤2 := by
      apply le_trans _ (low p hp)
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨ee,ep⟩ := mem_filter.mp he
        obtain ⟨ea,dist'e⟩ := mem_filter.mp ee
        exact mem_filter.mpr ⟨(mem_offDiag.mp ea).2.1,ep ▸ dist'e⟩
      · intro e he f hf eq
        exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq
    have ordered : E.card ≤ 2*A.card := calc
      E.card = _ := count
      _ ≤ ∑ _p∈A, 2 := sum_le_sum bound
      _ = _ := by simp [Nat.mul_comm]
    exact many.not_ge (Nat.div_le_of_le_mul ordered)
  obtain ⟨p,hp,three⟩ := pin
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp three
  exact ⟨p,hp,x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,z,(mem_filter.mp hz).1,
    hxy,hxz,hyz,(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩

/-- Encode each ordered realizing pair by its pin and one of two directions.
If two distinct sites have the same code at a pin, they must be opposite
there, which is impossible at the second distance. -/
theorem rare_of_two_directions (A : Finset Plane) (large : 4≤A.card) {d Q : ℝ}
    (positive : 0<d) (top : ∀ x∈A, ∀ y∈A, sqDist x y≤d^2 ∨ sqDist x y=Q)
    (axis : Plane → Plane → Bool)
    (direction : ∀ p∈A, ∀ x∈A, ∀ y∈A, dist p x=d → dist p y=d →
      axis p x=axis p y → x≠y → x 0+y 0=2*p 0 ∧ x 1+y 1=2*p 1) :
    pairMultiplicity A d≤A.card := by
  classical
  let E := A.offDiag.filter fun e => dist e.1 e.2=d
  let code (e : Plane×Plane) := (e.1,axis e.1 e.2)
  have bound : E.card≤(A ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro e he
      exact mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp he).1).1,mem_univ _⟩
    · rintro ⟨p,x⟩ hpx ⟨q,y⟩ hqy he
      obtain ⟨ep,ed⟩ := mem_filter.mp hpx
      obtain ⟨eq,fd⟩ := mem_filter.mp hqy
      obtain ⟨hp,hx,_⟩ := mem_offDiag.mp ep
      obtain ⟨hq,hy,_⟩ := mem_offDiag.mp eq
      have pq : p=q := congrArg Prod.fst he
      subst q
      have same : axis p x=axis p y := congrArg Prod.snd he
      apply Prod.ext rfl
      change x=y
      by_contra ne
      obtain ⟨a,b⟩ := direction p hp x hx y hy ed fd same ne
      exact no_opposite A large (sq_pos_of_pos positive) top hp hx hy
        (show sqDist p x=d^2 by change dist p x^2=d^2; rw [ed]) a b
  have ordered : E.card≤2*A.card := by simpa [Nat.mul_comm] using bound
  exact Nat.div_le_of_le_mul ordered

#print axioms midpoint_identity
#print axioms double_square
#print axioms fourth_site_impossible
#print axioms frequent_pin
#print axioms no_opposite
#print axioms rare_of_two_directions
end Erdos132.SecondDirection
