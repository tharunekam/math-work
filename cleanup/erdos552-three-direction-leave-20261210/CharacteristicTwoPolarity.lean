import Mathlib

/-! The cyclic Mersenne graph is a restriction of the affine polarity graph
in characteristic two. Direct field coordinates avoid discrete logarithms. -/
namespace Erdos552.CharacteristicTwoPolarity

abbrev NZ (K : Type*) [Zero K] := {x : K // x ≠ 0}
abbrev Vertex (K : Type*) [Zero K] := NZ K × NZ K

variable {K : Type*} [Field K]

theorem add_self_zero (htwo : (2 : K) = 0) (x : K) : x + x = 0 := by
  linear_combination x * htwo

def graph (htwo : (2 : K) = 0) : SimpleGraph (Vertex K) where
  Adj a b := a.1.val + b.1.val = a.2.val * b.2.val
  symm := ⟨by
    intro a b h
    change b.1.val + a.1.val = b.2.val * a.2.val
    calc
      b.1.val + a.1.val = a.1.val + b.1.val := add_comm _ _
      _ = a.2.val * b.2.val := h
      _ = b.2.val * a.2.val := mul_comm _ _⟩
  loopless := ⟨by
    intro a h
    change a.1.val + a.1.val = a.2.val * a.2.val at h
    exact (mul_ne_zero a.2.property a.2.property)
      (h.symm.trans (add_self_zero htwo _))⟩

/-- Two distinct vertices have at most one common neighbor. -/
theorem common_unique (htwo : (2 : K) = 0)
    {a b c d : Vertex K} (hab : a ≠ b)
    (hac : (graph htwo).Adj a c) (hbc : (graph htwo).Adj b c)
    (had : (graph htwo).Adj a d) (hbd : (graph htwo).Adj b d) : c = d := by
  change a.1.val + c.1.val = a.2.val * c.2.val at hac
  change b.1.val + c.1.val = b.2.val * c.2.val at hbc
  change a.1.val + d.1.val = a.2.val * d.2.val at had
  change b.1.val + d.1.val = b.2.val * d.2.val at hbd
  have ec : a.1.val - b.1.val = (a.2.val - b.2.val) * c.2.val := by
    linear_combination hac - hbc
  have ed : a.1.val - b.1.val = (a.2.val - b.2.val) * d.2.val := by
    linear_combination had - hbd
  have hu : a.2.val ≠ b.2.val := by
    intro hu
    have hx : a.1.val = b.1.val := by
      rw [hu, sub_self, zero_mul] at ec
      exact sub_eq_zero.mp ec
    exact hab (Prod.ext (Subtype.ext hx) (Subtype.ext hu))
  have prod : (a.2.val - b.2.val) * (c.2.val - d.2.val) = 0 := by
    linear_combination ed - ec
  have hv : c.2.val = d.2.val :=
    sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hu))
  rw [hv] at hac
  have hz : c.1.val = d.1.val := by linear_combination hac - had
  exact Prod.ext (Subtype.ext hz) (Subtype.ext hv)

/-- Direct C4 exclusion for the constructed simple graph. -/
theorem four_free (htwo : (2 : K) = 0) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained (graph htwo) := by
  intro hc
  obtain ⟨f⟩ := hc
  have h02 : f (0 : Fin 4) ≠ f (2 : Fin 4) := by
    intro he
    have hf := f.injective he
    exact (by decide : (0 : Fin 4) ≠ 2) hf
  have h01 : (graph htwo).Adj (f (0 : Fin 4)) (f (1 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h21 : (graph htwo).Adj (f (2 : Fin 4)) (f (1 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h03 : (graph htwo).Adj (f (0 : Fin 4)) (f (3 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have h23 : (graph htwo).Adj (f (2 : Fin 4)) (f (3 : Fin 4)) :=
    f.toHom.map_rel (by decide)
  have he := common_unique htwo h02 h01 h21 h03 h23
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective he)

/-- The exact three classes of missing common neighbors in field coordinates. -/
theorem common_iff (htwo : (2 : K) = 0) {a b : Vertex K} (hab : a ≠ b) :
    (∃ c : Vertex K, (graph htwo).Adj a c ∧ (graph htwo).Adj b c) ↔
    a.1.val ≠ b.1.val ∧ a.2.val ≠ b.2.val ∧
      a.1.val * b.2.val ≠ b.1.val * a.2.val := by
  constructor
  · rintro ⟨c, hc, hd⟩
    change a.1.val + c.1.val = a.2.val * c.2.val at hc
    change b.1.val + c.1.val = b.2.val * c.2.val at hd
    have e : a.1.val - b.1.val = (a.2.val - b.2.val) * c.2.val := by
      linear_combination hc - hd
    have hu : a.2.val ≠ b.2.val := by
      intro hu
      rw [hu, sub_self, zero_mul] at e
      exact hab (Prod.ext (Subtype.ext (sub_eq_zero.mp e)) (Subtype.ext hu))
    have hx : a.1.val ≠ b.1.val := by
      intro hx
      rw [hx, sub_self] at e
      exact (mul_ne_zero (sub_ne_zero.mpr hu) c.2.property) e.symm
    have cross : a.1.val * b.2.val - b.1.val * a.2.val =
        (a.2.val - b.2.val) * c.1.val := by
      linear_combination b.2.val * hc - a.2.val * hd
    refine ⟨hx, hu, ?_⟩
    intro he
    rw [he, sub_self] at cross
    exact (mul_ne_zero (sub_ne_zero.mpr hu) c.1.property) cross.symm
  · rintro ⟨hx, hu, hcross⟩
    let w : K := (a.1.val - b.1.val) / (a.2.val - b.2.val)
    let z : K := a.2.val * w - a.1.val
    have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hu)
    have e : (a.2.val - b.2.val) * w = a.1.val - b.1.val := by
      dsimp [w]
      field_simp [sub_ne_zero.mpr hu] <;> ring
    have cross : (a.2.val - b.2.val) * z =
        a.1.val * b.2.val - b.1.val * a.2.val := by
      dsimp [z]
      linear_combination a.2.val * e
    have hz : z ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at cross
      exact hcross (sub_eq_zero.mp cross.symm)
    refine ⟨(⟨z, hz⟩, ⟨w, hw⟩), ?_, ?_⟩
    · change a.1.val + z = a.2.val * w
      dsimp [z]
      ring
    · change b.1.val + z = b.2.val * w
      dsimp [z]
      linear_combination e

/-- One neighbor in each other nonzero first-coordinate fiber. -/
theorem fiber (htwo : (2 : K) = 0) (a : Vertex K) (y : NZ K) :
    (∃! v : NZ K, (graph htwo).Adj a (y, v)) ↔ y ≠ a.1 := by
  constructor
  · rintro ⟨v, hv, _⟩ he
    change a.1.val + y.val = a.2.val * v.val at hv
    rw [he, add_self_zero htwo] at hv
    exact (mul_ne_zero a.2.property v.property) hv.symm
  · intro hy
    have hsum : a.1.val + y.val ≠ 0 := by
      intro hzero
      have hy' : y.val = a.1.val := by
        linear_combination hzero - add_self_zero htwo a.1.val
      exact hy (Subtype.ext hy')
    let v : NZ K := ⟨(a.1.val + y.val) / a.2.val, div_ne_zero hsum a.2.property⟩
    refine ⟨v, ?_, ?_⟩
    · change a.1.val + y.val = a.2.val * ((a.1.val + y.val) / a.2.val)
      field_simp [a.2.property] <;> ring
    · intro w hw
      change a.1.val + y.val = a.2.val * w.val at hw
      apply Subtype.ext
      change w.val = (a.1.val + y.val) / a.2.val
      apply (eq_div_iff a.2.property).mpr
      linear_combination -hw

end Erdos552.CharacteristicTwoPolarity

#print axioms Erdos552.CharacteristicTwoPolarity.add_self_zero
#print axioms Erdos552.CharacteristicTwoPolarity.common_unique
#print axioms Erdos552.CharacteristicTwoPolarity.four_free
#print axioms Erdos552.CharacteristicTwoPolarity.common_iff
#print axioms Erdos552.CharacteristicTwoPolarity.fiber
