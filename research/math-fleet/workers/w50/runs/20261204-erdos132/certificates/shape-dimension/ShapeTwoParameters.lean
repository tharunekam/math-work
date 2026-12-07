import ShapeSpokeCounts

namespace Erdos132.ShapeField

open Finset
open scoped Classical

/-- The smallest real subfield containing the chosen parameters and closed
under taking real square roots. Defining it by its universal property provides
an explicit membership induction independent of a transcendence basis. -/
def constructed (T : Finset ℝ) : Subfield ℝ where
  carrier := {x | ∀K : Subfield ℝ, squareClosed K → (∀t∈T,t∈K) → x∈K}
  zero_mem' := fun K _ _ => K.zero_mem
  one_mem' := fun K _ _ => K.one_mem
  add_mem' := fun hx hy K c t => K.add_mem (hx K c t) (hy K c t)
  mul_mem' := fun hx hy K c t => K.mul_mem (hx K c t) (hy K c t)
  neg_mem' := fun hx K c t => K.neg_mem (hx K c t)
  inv_mem' := fun hx K c t => K.inv_mem (hx K c t)

theorem seed {T : Finset ℝ} {t : ℝ} (ht : t∈T) : t∈constructed T :=
  fun K _ all => all t ht

theorem closed_constructed (T : Finset ℝ) : squareClosed (constructed T) := by
  intro x hx K closed roots
  exact closed x (hx K closed roots)

theorem constructed_mono {A B : Finset ℝ} (sub : A⊆B) : constructed A≤constructed B := by
  intro x hx K closed roots
  exact hx K closed (fun t ht => roots t (sub ht))

/-- If the second coordinate is still outside the enlarged square-closed field
after adjoining the first coordinate, no spoke has an old squared length. -/
theorem pair_no_old {K F : Subfield ℝ} (closed : squareClosed F) (sub : K≤F)
    {x p : Site} (hx : x.1∈F) (hy : x.2∉F) (hp : rationalOver K p) :
    lengthSq x p∉K := by
  intro seen
  have square : (x.2-p.2)^2∈F := by
    have id : (x.2-p.2)^2 = lengthSq x p-(x.1-p.1)^2 := by dsimp [lengthSq]; ring
    rw [id]
    exact F.sub_mem (sub seen) (F.pow_mem (F.sub_mem hx (sub hp.1)) 2)
  exact hy (by simpa only [sub_add_cancel] using F.add_mem (closed _ square) (sub hp.2))

theorem pair_no_collision {K F : Subfield ℝ} (sub : K≤F) {x q r : Site}
    (freshX : x.1∉K) (hx : x.1∈F) (freshY : x.2∉F)
    (hq : rationalOver K q) (hr : rationalOver K r) (apart : q≠r) :
    lengthSq x q≠lengthSq x r := by
  intro same
  let a := 2*(r.1-q.1)
  let b := 2*(r.2-q.2)
  let c := r.1^2+r.2^2-(q.1^2+q.2^2)
  have two : (2:ℝ)∈K := by exact_mod_cast K.natCast_mem 2
  have ha : a∈K := K.mul_mem two (K.sub_mem hr.1 hq.1)
  have hb : b∈K := K.mul_mem two (K.sub_mem hr.2 hq.2)
  have hc : c∈K := K.sub_mem (K.add_mem (K.pow_mem hr.1 2) (K.pow_mem hr.2 2))
    (K.add_mem (K.pow_mem hq.1 2) (K.pow_mem hq.2 2))
  have eq : a*x.1+b*x.2=c := by
    dsimp only [a,b,c]
    unfold lengthSq at same
    linear_combination same
  by_cases bz : b=0
  · have az : a≠0 := by
      intro az
      apply apart
      apply Prod.ext
      · dsimp [a] at az; linarith
      · dsimp [b] at bz; linarith
    have xe : x.1=c/a := (eq_div_iff_mul_eq az).mpr (by rw [bz] at eq; linarith only [eq])
    exact freshX (by rw [xe]; exact K.div_mem hc ha)
  · have ye : x.2=(c-a*x.1)/b := (eq_div_iff_mul_eq bz).mpr (by linarith only [eq])
    exact freshY (by rw [ye]; exact F.div_mem (F.sub_mem (sub hc) (F.mul_mem (sub ha) hx)) (sub hb))

theorem all_new_spokes {K F : Subfield ℝ} (closed : squareClosed F) (sub : K≤F)
    (A : Finset Site) (old : Finset ℝ) (x : Site) (sites : ∀p∈A,rationalOver K p)
    (labels : ∀d∈old,d∈K) (first : x.1∉K) (inside : x.1∈F) (second : x.2∉F) :
    ((A.image (lengthSq x)) \ old).card=A.card := by
  classical
  have inject : Set.InjOn (lengthSq x) (↑A : Set Site) := by
    intro q hq r hr same
    by_contra apart
    exact pair_no_collision sub first inside second (sites _ hq) (sites _ hr) apart same
  have eq : A.image (lengthSq x) \ old=A.image (lengthSq x) := by
    ext d
    constructor
    · intro h; exact (Finset.mem_sdiff.mp h).1
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hp,
        fun oldhit => pair_no_old closed sub inside second (sites _ hp) (labels _ oldhit)⟩
  rw [eq, Finset.card_image_of_injOn inject]

#print axioms closed_constructed
#print axioms pair_no_old
#print axioms pair_no_collision
#print axioms all_new_spokes

end Erdos132.ShapeField
