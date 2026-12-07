module
prelude
public import AnchoredReconstruction
@[expose] public section

namespace Erdos132.FiveColourAnchor

def Separated {V : Type} (g : V → V → Fin 5) : Prop :=
  ∀ v : Frame V, v.Distinct → admissible (shape g v) → ∀ x y : V,
    v.Avoids x → v.Avoids y → signature g v x = signature g v y → x=y

/-- A local model containing the four named sites and the two sites to compare. -/
def SixCovered {A W V : Type} (bank : A → W → W → Fin 5) (g : V → V → Fin 5) : Prop :=
  ∀ (v : Frame V) (x y : V), v.Distinct → v.Avoids x → v.Avoids y →
    ∃ (m : A) (e : Relabelling (bank m) g) (u : Frame W) (a b : W),
      u.map e.site = v ∧ e.site a = x ∧ e.site b = y

private theorem source_distinct {W V : Type} (f : W → V) (u : Frame W)
    (hd : (u.map f).Distinct) : u.Distinct := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hd
  exact ⟨fun e => ab (congrArg f e),fun e => ac (congrArg f e),
         fun e => ad (congrArg f e),fun e => bc (congrArg f e),
         fun e => bd (congrArg f e),fun e => cd (congrArg f e)⟩

private theorem source_outside {W V : Type} (f : W → V) (u : Frame W) (a : W)
    (h : (u.map f).Avoids (f a)) : u.Avoids a := by
  obtain ⟨a₀,a₁,a₂,a₃⟩ := h
  exact ⟨fun e => a₀ (congrArg f e),fun e => a₁ (congrArg f e),
    fun e => a₂ (congrArg f e),fun e => a₃ (congrArg f e)⟩

/-- Equality of exterior signatures on a larger table is detectable on just six sites. -/
theorem separated_of_local {A W V : Type} (bank : A → W → W → Fin 5)
    (g : V → V → Fin 5) (models : ∀ m, Separated (bank m)) (cover : SixCovered bank g) :
    Separated g := by
  intro v distinct shapeOk x y xout yout same
  obtain ⟨m,e,u,a,b,frame,xa,yb⟩ := cover v x y distinct xout yout
  subst v
  subst x
  subst y
  have du := source_distinct e.site u distinct
  have au := source_outside e.site u a xout
  have bu := source_outside e.site u b yout
  have transport := shape_transport (bank m) g e.site e.hue e.hue_inj e.edges u du
  rw [transport] at shapeOk
  have ha := signature_transport (bank m) g e.site e.hue e.hue_inj e.edges u du a au
  have hb := signature_transport (bank m) g e.site e.hue e.hue_inj e.edges u du b bu
  have eq := models m u du shapeOk a b au bu (ha.symm.trans (same.trans hb))
  exact congrArg e.site eq

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.separated_of_local
