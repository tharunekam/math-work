import CyclotomicChordReflection
import CyclotomicTrilateration

namespace Erdos132.CyclotomicExceptionalResidues

open Erdos132.SplitCircle Erdos132.CyclotomicChordReflection

variable {t : ℕ} {K L : Type*} [Field K] [Field L]

theorem square_center (u : K) (hu : u≠0) : square (0,0) u = 1 := by
  simp [square,hu]

theorem inverse_offset (ht : 0<t) {g : L} (hg : IsPrimitiveRoot g t) (a : Fin t) :
    g^(t-a.val)=(g^a.val)⁻¹ := by
  have nz := pow_ne_zero a.val (hg.isUnit ht.ne').ne_zero
  have prod : g^a.val*g^(t-a.val)=1 := by
    rw [←pow_add,Nat.add_sub_of_le a.isLt.le,hg.pow_eq_one]
  calc
    g^(t-a.val) = (g^a.val)⁻¹*(g^a.val*g^(t-a.val)) := by
      rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    _ = (g^a.val)⁻¹ := by rw [prod,mul_one]

theorem square_at_root (ht : 0<t) {g : L} (hg : IsPrimitiveRoot g t)
    (m : ℕ) (a : Fin t) :
    square (g^m,(g^m)⁻¹) (g^a.val) = chord (g^(m+(t-a.val))) := by
  rw [pow_add,inverse_offset ht hg]
  have hm := pow_ne_zero m (hg.isUnit ht.ne').ne_zero
  have ha := pow_ne_zero a.val (hg.isUnit ht.ne').ne_zero
  unfold square chord
  field_simp [hm,ha] <;> ring

/-- If an arbitrary point of the split unit conic has an old chord to
one polygon site, it is itself a polygon site. This also excludes the
unlisted points of the residual conic in a finite enumeration. -/
theorem on_conic_is_site (ht : 0<t) {g : L} (hg : IsPrimitiveRoot g t) {Q : L × L}
    (unit : Q.1*Q.2=1) (a e : Fin t)
    (old : square Q (g^a.val)=chord (g^e.val)) :
    ∃ m : ℕ, Q=(g^m,(g^m)⁻¹) := by
  rcases Q with ⟨x,y⟩
  change x*y=1 at unit
  have hx : x≠0 := by intro h; simp [h] at unit
  have hy : y=x⁻¹ := by
    calc
      y = x⁻¹*(x*y) := by rw [←mul_assoc,inv_mul_cancel₀ hx,one_mul]
      _ = x⁻¹ := by rw [unit,mul_one]
  subst y
  have nz := (hg.isUnit ht.ne').ne_zero
  have ha := pow_ne_zero a.val nz
  have he := pow_ne_zero e.val nz
  have rpos := pow_ne_zero (a.val+e.val) nz
  have matchingChord : square (g^(a.val+e.val),(g^(a.val+e.val))⁻¹) (g^a.val) = chord (g^e.val) := by
    rw [pow_add]
    unfold square chord
    field_simp [ha,he] <;> ring
  rcases equal_unit_chords ha hx rpos (old.trans matchingChord.symm) with first | second
  · exact ⟨a.val+e.val,by rw [first]⟩
  · have left : x*(g^a.val*g^e.val)=(g^a.val)^2 := by simpa only [pow_add] using second
    have cancelling : x*g^e.val=g^a.val := by
      apply mul_left_cancel₀ ha
      calc
        g^a.val*(x*g^e.val)=x*(g^a.val*g^e.val) := by ring
        _=(g^a.val)^2 := left
        _=g^a.val*g^a.val := by ring
    have val : x=g^(a.val+(t-e.val)) := by
      rw [pow_add,inverse_offset ht hg,←cancelling]
      field_simp [he]
    exact ⟨_,by rw [val]⟩

theorem determines {P P' : K × K} (ht : 0<t) {z : K} (hz : IsPrimitiveRoot z t)
    (u v w : Fin t) (vu : v≠u) (wu : w≠u) (vw : v≠w)
    (U : square P (z^u.val)=square P' (z^u.val))
    (V : square P (z^v.val)=square P' (z^v.val))
    (W : square P (z^w.val)=square P' (z^w.val)) : P=P' := by
  have inj : Function.Injective (fun a : Fin t => z^a.val) :=
    fun a b eqz => Fin.ext (hz.pow_inj a.isLt b.isLt eqz)
  have nz := (hz.isUnit ht.ne').ne_zero
  exact three_sites_determine (pow_ne_zero _ nz) (pow_ne_zero _ nz) (pow_ne_zero _ nz)
    (inj.ne vu) (inj.ne wu) (inj.ne vw) U V W

/-- All three old labels specialize. Their triple pins lift either
exceptional residue to the corresponding exceptional characteristic-zero point. -/
theorem exceptional_lifts (ht : 0<t) {z : K} {g : L} (hz : IsPrimitiveRoot z t)
    (hg : IsPrimitiveRoot g t) (h2 : (2:L)≠0) (h3 : (3:L)≠0)
    (P : K × K) (Q : L × L) (I E : Fin 3 → Fin t) (inj : Function.Injective I)
    (old : ∀ a, square P (z^(I a).val)=chord (z^(E a).val))
    (red : ∀ a, square Q (g^(I a).val)=chord (g^(E a).val)) :
    (Q=(0,0) → P=(0,0)) ∧
    (Q.1*Q.2=1 → ∃ m : ℕ, P=(z^m,(z^m)⁻¹)) := by
  have vu := inj.ne (by decide : (1:Fin 3)≠0)
  have wu := inj.ne (by decide : (2:Fin 3)≠0)
  have vw := inj.ne (by decide : (1:Fin 3)≠2)
  constructor
  · rintro rfl
    have all (a : Fin 3) : square P (z^(I a).val)=square (0,0) (z^(I a).val) := by
      rw [old,square_center _ (pow_ne_zero _ (hz.isUnit ht.ne').ne_zero)]
      apply one_chord_lifts ht hz hg h2 h3
      exact (red a).symm.trans (square_center _ (pow_ne_zero _ (hg.isUnit ht.ne').ne_zero))
    exact determines ht hz _ _ _ vu wu vw (all 0) (all 1) (all 2)
  · intro conic
    obtain ⟨m,rfl⟩ := on_conic_is_site ht hg conic (I 0) (E 0) (red 0)
    refine ⟨m,?_⟩
    have all (a : Fin 3) : square P (z^(I a).val)=square (z^m,(z^m)⁻¹) (z^(I a).val) := by
      rw [old,square_at_root ht hz m (I a)]
      apply old_chords_lift ht hz hg
      exact (red a).symm.trans (square_at_root ht hg m (I a))
    exact determines ht hz _ _ _ vu wu vw (all 0) (all 1) (all 2)

#print axioms Erdos132.CyclotomicExceptionalResidues.on_conic_is_site
#print axioms Erdos132.CyclotomicExceptionalResidues.exceptional_lifts

end Erdos132.CyclotomicExceptionalResidues
