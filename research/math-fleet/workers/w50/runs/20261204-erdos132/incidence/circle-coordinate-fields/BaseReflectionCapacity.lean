import ReflectionPersistence

namespace Erdos132.BaseReflectionCapacity
open Finset ReflectionPersistence DenseFieldMirror
open scoped ComplexConjugate Classical

/-- Lexicographic order on Cartesian coordinates only orients a pair. -/
def earlier (x y : ℂ) : Prop := x.re < y.re ∨ x.re = y.re ∧ x.im < y.im

private theorem reverse {x y : ℂ} (ne : x ≠ y) : earlier y x ↔ ¬ earlier x y := by
  have distinct : x.re ≠ y.re ∨ x.im ≠ y.im := by
    by_contra! h
    exact ne (Complex.ext h.1 h.2)
  unfold earlier
  rcases lt_trichotomy x.re y.re with h|h|h
  · simp [h, h.not_gt, h.ne, Ne.symm h.ne]
  · have im : x.im ≠ y.im := distinct.resolve_left (not_not.mpr h)
    simp only [h, lt_irrefl, eq_self, true_and, false_or, not_lt]
    exact ⟨le_of_lt, fun le => lt_of_le_of_ne le im.symm⟩
  · simp [h, h.not_gt, h.ne, Ne.symm h.ne]

noncomputable def side (U : Finset ℂ) (f : ℂ → ℂ) : Finset ℂ :=
  (moved U f).filter fun x => earlier x (f x)

/-- Every nonfixed pair in a restriction of an involution has precisely
one oriented representative. -/
theorem twice (U : Finset ℂ) (f : ℂ → ℂ) (inv : Function.Involutive f) :
    (moved U f).card = 2*(side U f).card := by
  classical
  let M := moved U f
  let N := M.filter fun x => ¬ earlier x (f x)
  have stable (x : ℂ) (hx : x ∈ M) : f x ∈ M := by
    obtain ⟨xb,fb,diff⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨fb, (inv x).symm ▸ xb, by simpa only [inv x] using diff.symm⟩
  have twoParts : (side U f).card + N.card = M.card := card_filter_add_card_filter_not _ 
  have same : (side U f).image f = N := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨xm,lt⟩ := mem_filter.mp hx
      have ne := (mem_filter.mp xm).2.2
      refine mem_filter.mpr ⟨stable x xm, ?_⟩
      rw [inv x]
      exact fun rev => ((reverse ne.symm).mp rev) lt
    · intro hy
      obtain ⟨ym,notlt⟩ := mem_filter.mp hy
      have ne := (mem_filter.mp ym).2.2
      refine mem_image.mpr ⟨f y, mem_filter.mpr ⟨stable _ ym,?_⟩,inv y⟩
      rw [inv y]
      exact (reverse ne.symm).mpr notlt
  have eq : (side U f).card = N.card := by
    rw [← same, card_image_of_injective _ inv.injective]
  change M.card = 2*(side U f).card
  omega

theorem swap {x y : ℂ} (ne : x ≠ y) : reflectPair x y x = y ∧ reflectPair x y y = x := by
  have dn : conj y - conj x ≠ 0 := sub_ne_zero.mpr (fun h => ne.symm ((starRingEnd ℂ).injective h))
  constructor
  · simp [reflectPair]
  · unfold reflectPair
    rw [div_mul_cancel₀ _ dn]
    ring

private theorem determined {a b A B x y : ℂ} (ne : x ≠ y)
    (xx : anti a b x = anti A B x) (yy : anti a b y = anti A B y) :
    anti a b = anti A B := by
  change a*conj x+b = A*conj x+B at xx
  change a*conj y+b = A*conj y+B at yy
  have zero : (a-A)*(conj x-conj y)=0 := by linear_combination xx-yy
  have same : a=A := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
    (sub_ne_zero.mpr (fun h => ne ((starRingEnd ℂ).injective h))))
  subst A
  have same' : b=B := by linear_combination xx
  rw [same']

/-- The actual maximal number of disjoint, nonfixed swapped pairs of the
base. The finite supremum runs only over bisectors of pairs in the base. -/
noncomputable def capacity (U : Finset ℂ) : ℕ :=
  U.offDiag.sup fun e => (side U (reflectPair e.1 e.2)).card

theorem bound (U : Finset ℂ) (a b : ℂ) (inv : Function.Involutive (anti a b)) :
    (moved U (anti a b)).card ≤ 2*capacity U := by
  classical
  by_cases h : (moved U (anti a b)).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨xu,yu,ne⟩ := mem_filter.mp hx
    let y := anti a b x
    have pair : (x,y) ∈ U.offDiag := mem_offDiag.mpr ⟨xu,yu,ne.symm⟩
    have eqx : reflectPair x y x = y := (swap ne.symm).1
    have eqy : reflectPair x y y = x := (swap ne.symm).2
    obtain ⟨c,d,repr,_⟩ := explicit x y ne.symm
    have maps : anti a b = reflectPair x y :=
      (determined ne.symm (show anti a b x = anti c d x from eqx.symm.trans (repr x))
        (show anti a b y = anti c d y from (inv x).trans (eqy.symm.trans (repr y)))).trans
          (funext repr).symm
    have cap : (side U (reflectPair x y)).card ≤ capacity U := Finset.le_sup pair
    rw [twice U _ inv, maps]
    exact Nat.mul_le_mul_left 2 cap
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [empty]

theorem upper (U : Finset ℂ) : 2*capacity U ≤ U.card := by
  classical
  have cap : capacity U ≤ U.card / 2 := by
    apply Finset.sup_le
    rintro ⟨x,y⟩ hp
    have ne := (mem_offDiag.mp hp).2.2
    obtain ⟨a,b,repr,inv⟩ := explicit x y ne
    have maps : reflectPair x y = anti a b := funext repr
    have part := twice U _ inv
    have sz : (moved U (anti a b)).card ≤ U.card := card_le_card (filter_subset _ _)
    change (side U (reflectPair x y)).card ≤ U.card / 2
    rw [maps]
    omega
  omega

theorem lower {U : Finset ℂ} (two : 2 ≤ U.card) : 1 ≤ capacity U := by
  classical
  obtain ⟨x,xb,y,yb,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  obtain ⟨a,b,repr,inv⟩ := explicit x y ne
  have swapped : anti a b x = y := (repr x).symm.trans (swap ne).1
  have pos : 0 < (moved U (anti a b)).card := Finset.card_pos.mpr
    ⟨x, mem_filter.mpr ⟨xb,swapped.symm ▸ yb,fun eq => ne (eq.symm.trans swapped)⟩⟩
  have cap := bound U a b inv
  omega

end Erdos132.BaseReflectionCapacity
#print axioms Erdos132.BaseReflectionCapacity.twice
#print axioms Erdos132.BaseReflectionCapacity.swap
#print axioms Erdos132.BaseReflectionCapacity.bound
#print axioms Erdos132.BaseReflectionCapacity.upper
#print axioms Erdos132.BaseReflectionCapacity.lower
