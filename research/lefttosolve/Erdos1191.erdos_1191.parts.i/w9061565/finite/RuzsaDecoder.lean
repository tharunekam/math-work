import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace RuzsaDecoder

variable {A G F : Type*} [AddCommGroup A] [AddCommGroup G] [Field F]

/-- One field inversion recovers the lower exponential coordinate. -/
theorem field_decode {q u v : F} (hq : q ≠ 1) (he : u * (q-1) = v) :
    u = v / (q-1) := by
  apply Eq.symm
  exact (div_eq_iff (sub_ne_zero.mpr hq)).mpr he.symm

theorem field_unique {q u u' v : F} (hq : q ≠ 1)
    (h1 : u*(q-1) = v) (h2 : u'*(q-1) = v) : u = u' :=
  (field_decode hq h1).trans (field_decode hq h2).symm

/-- A nonzero ordinate difference has exactly one nonzero lower coordinate. -/
theorem unique_nonzero_solution {q v : F} (hq : q ≠ 1) (hv : v ≠ 0) :
    ∃! u : F, u ≠ 0 ∧ u*(q-1) = v := by
  have hd : q-1 ≠ 0 := sub_ne_zero.mpr hq
  refine ⟨v/(q-1), ⟨div_ne_zero hv hd, ?_⟩, ?_⟩
  · exact ((div_eq_iff hd).mp (rfl : v/(q-1) = v/(q-1))).symm
  · intro u hu
    exact field_decode hq hu.2

/-- The exponent coordinate is a faithful multiplicative character of an
additive group. Index and ordinate are additive projections of ambient marks. -/
structure Chart (A G F : Type*) [AddCommGroup A] [AddCommGroup G] [Field F] where
  index : A →+ G
  ordinate : A →+ F
  exp : G → F
  exp_zero : exp 0 = 1
  exp_add : ∀ j d, exp (j+d) = exp j * exp d
  exp_injective : Function.Injective exp
  indexShift : G
  scale : F
  scale_ne_zero : scale ≠ 0
  intercept : F

def Chart.OnGraph (C : Chart A G F) (a : A) : Prop :=
  C.ordinate a = C.scale * C.exp (C.index a + C.indexShift) + C.intercept

theorem exp_ne_zero (C : Chart A G F) (j : G) : C.exp j ≠ 0 := by
  intro hz
  have h := C.exp_add j (-j)
  rw [add_neg_cancel, C.exp_zero, hz, zero_mul] at h
  exact one_ne_zero h

theorem character_difference (C : Chart A G F) (lo hi : G) :
    C.exp hi - C.exp lo = C.exp lo * (C.exp (hi-lo) - 1) := by
  have hr : lo + (hi-lo) = hi := by abel
  calc
    C.exp hi - C.exp lo = C.exp (lo+(hi-lo)) - C.exp lo := by rw [hr]
    _ = _ := by rw [C.exp_add]; ring

/-- Both endpoints lie on an affine Ruzsa graph. The ordinate difference
determines the lower exponent for a specified nonzero index difference. -/
theorem decode_lower (C : Chart A G F) {a b : A} (ha : C.OnGraph a) (hb : C.OnGraph b)
    (hindex : C.index b ≠ C.index a) :
    C.exp (C.index a + C.indexShift) =
      (C.ordinate b - C.ordinate a) / (C.scale * (C.exp (C.index b - C.index a) - 1)) := by
  have hz : C.exp (C.index b - C.index a) ≠ 1 := by
    intro hh
    have h := C.exp_injective (hh.trans C.exp_zero.symm)
    exact hindex (sub_eq_zero.mp h)
  have hd : C.scale * (C.exp (C.index b - C.index a) - 1) ≠ 0 :=
    mul_ne_zero C.scale_ne_zero (sub_ne_zero.mpr hz)
  have hshift : (C.index b+C.indexShift) - (C.index a+C.indexShift) =
      C.index b - C.index a := by abel
  apply Eq.symm
  apply (div_eq_iff hd).mpr
  calc
    C.ordinate b - C.ordinate a =
        C.scale * (C.exp (C.index b+C.indexShift) - C.exp (C.index a+C.indexShift)) := by
      rw [hb, ha]
      ring
    _ = _ := by rw [character_difference, hshift]; ring

/-- The lower ambient ordinate can be decoded without the scale or a discrete logarithm. -/
theorem decode_ordinate (C : Chart A G F) {a b : A} (ha : C.OnGraph a)
    (hb : C.OnGraph b) (hi : C.index b ≠ C.index a) :
    C.ordinate a = (C.ordinate b - C.ordinate a) / (C.exp (C.index b-C.index a)-1) +
      C.intercept := by
  have hq : C.exp (C.index b-C.index a) ≠ 1 := by
    intro h
    exact hi (sub_eq_zero.mp (C.exp_injective (h.trans C.exp_zero.symm)))
  have hd := mul_ne_zero C.scale_ne_zero (sub_ne_zero.mpr hq)
  have he := (div_eq_iff hd).mp (decode_lower C ha hb hi).symm
  have hprod : (C.scale * C.exp (C.index a+C.indexShift)) *
      (C.exp (C.index b-C.index a)-1) = C.ordinate b-C.ordinate a := by
    rw [he]
    ring
  calc
    C.ordinate a = C.scale*C.exp (C.index a+C.indexShift)+C.intercept := ha
    _ = _ := by rw [field_decode hq hprod]

/-- A genuine nonzero core step cannot have zero field ordinate difference. -/
theorem ordinate_difference_ne_zero (C : Chart A G F) {a b : A}
    (ha : C.OnGraph a) (hb : C.OnGraph b) (hi : C.index b ≠ C.index a) :
    C.ordinate b - C.ordinate a ≠ 0 := by
  intro hz
  have he := decode_lower C ha hb hi
  rw [hz, zero_div] at he
  exact exp_ne_zero C _ he

/-- For a fixed pair of projected differences there is at most one ordered
pair in a core with one integer representative per index. -/
theorem projected_difference_unique (C : Chart A G F) {S : Set A}
    (hgraph : ∀ a ∈ S, C.OnGraph a) (hrep : Set.InjOn C.index S)
    {a b u v : A} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hne : b ≠ a) (hidx : C.index b - C.index a = C.index v - C.index u)
    (hord : C.ordinate b - C.ordinate a = C.ordinate v - C.ordinate u) :
    a = u ∧ b = v := by
  have h1 : C.index b ≠ C.index a := fun h => hne (hrep hb ha h)
  have h2 : C.index v ≠ C.index u := by
    intro h
    rw [h, sub_self] at hidx
    exact h1 (sub_eq_zero.mp hidx)
  have hleft := decode_lower C (hgraph a ha) (hgraph b hb) h1
  have hright := decode_lower C (hgraph u hu) (hgraph v hv) h2
  rw [hidx, hord] at hleft
  have hs := C.exp_injective (hleft.trans hright.symm)
  have hlow : C.index a = C.index u := add_right_cancel hs
  have hhigh : C.index b = C.index v := by
    rw [hlow] at hidx
    have h := congrArg (fun z => z + C.index u) hidx
    simpa only [sub_add_cancel] using h
  exact ⟨hrep ha hu hlow, hrep hb hv hhigh⟩

theorem difference_unique (C : Chart A G F) {S : Set A}
    (hgraph : ∀ a ∈ S, C.OnGraph a) (hrep : Set.InjOn C.index S)
    {a b u v : A} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hne : b ≠ a) (he : b-a = v-u) : a = u ∧ b = v := by
  apply projected_difference_unique C hgraph hrep ha hb hu hv hne
  · simpa only [map_sub] using congrArg C.index he
  · simpa only [map_sub] using congrArg C.ordinate he

/-- A core that admits an affine exponential chart and is injective in the
projected exponent coordinate is Sidon, including its double summands. -/
theorem core_isSidon (C : Chart A G F) {S : Set A}
    (hgraph : ∀ a ∈ S, C.OnGraph a) (hrep : Set.InjOn C.index S) : IsSidon S := by
  intro a ha b hb u hu v hv he
  by_cases h : a = b
  · subst b
    exact Or.inl ⟨rfl, add_left_cancel he⟩
  · have hd : a-b = v-u := sub_eq_sub_iff_add_eq_add.mpr
        (by simpa only [add_comm b v] using he)
    obtain ⟨hbu,hav⟩ := difference_unique C hgraph hrep hb ha hu hv h hd
    exact Or.inr ⟨hav,hbu.symm⟩

end RuzsaDecoder
