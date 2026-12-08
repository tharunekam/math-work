import Eleven5471HexFrame
import Eleven5471Trials
import FieldQuotaGeometry

noncomputable section
namespace Erdos132.ElevenHexMeasurements
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ElevenHexTrials (core raw gram vertex delta large d)
open Erdos132.FieldTables (ElevenCoreContext)
open Erdos132.FieldTables.Exceptional.Signature (old)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)

theorem old_metric {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j)) (i j : Fin 7) :
    sqDist (x i.val) (x j.val)=(R 0)^2*(core i.val j.val:ℝ) := by
  have same : ∀k : Fin 7,Erdos132.ElevenRoot5471HexFrame.vertex k=vertex k.val := by decide +kernel
  simpa only [same,Erdos132.TwelveAxial.level,core,delta] using
    Erdos132.ElevenRoot5471HexFrame.core_metric ctx edge i j

theorem old_scale {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (k : Fin 3) : (R k.val)^2=(R 0)^2*(Erdos132.ElevenHexTrials.old k:ℝ) := by
  have h1 := old_metric ctx edge (1:Fin 7) (2:Fin 7)
  have h2 := old_metric ctx edge (1:Fin 7) (3:Fin 7)
  have e1 : old word5471 (1:Fin 7) (2:Fin 7)=1 := by decide +kernel
  have e2 : old word5471 (1:Fin 7) (3:Fin 7)=2 := by decide +kernel
  simp only [sqDist,edge (1:Fin 7) 2 (by decide),e1] at h1
  simp only [sqDist,edge (1:Fin 7) 3 (by decide),e2] at h2
  fin_cases k <;> norm_num [Erdos132.ElevenHexTrials.old,core,delta,vertex,List.getD] at h1 h2 ⊢ <;> first | exact h1 | exact h2 | ring

/-- A nonzero triangle Gram factor and three measured integer spoke squares
determine all seven actual squared distances from the observer. -/
theorem projected {x : ℕ→Plane} {s : ℝ} (sp : 0<s)
    (coreDist : ∀i j : Fin 7,sqDist (x i.val) (x j.val)=s*(core i.val j.val:ℝ))
    (a b c i : Fin 7) (u v w : ℤ) (p : Plane)
    (aa : sqDist p (x a.val)=s*(u:ℝ)) (ab : sqDist p (x b.val)=s*(v:ℝ))
    (ac : sqDist p (x c.val)=s*(w:ℝ)) :
    (gram a.val b.val c.val:ℝ)*sqDist p (x i.val)=s*(raw a.val b.val c.val u v w i.val:ℝ) := by
  have g := Erdos132.FieldQuota.gram_difference (x a.val) (x b.val) (x c.val) p (x i.val)
  dsimp only at g
  rw [coreDist a b,coreDist a c,coreDist b c,aa,ab,ac,coreDist i a,coreDist i b,coreDist i c] at g
  have eq : s^2*((gram a.val b.val c.val:ℝ)*sqDist p (x i.val)-s*(raw a.val b.val c.val u v w i.val:ℝ))=0 := by
    unfold gram raw
    push_cast
    linear_combination g
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 sp.ne'))

/-- Cancel a measured real Gram factor without rounding the certified
integer residuals. Both scale factors are strictly positive. -/
theorem scaled_iff {G D : ℤ} {s Z : ℝ} (g : 0<G) (sp : 0<s)
    (project : (G:ℝ)*Z=s*(D:ℝ)) (k : ℤ) : Z=s*(k:ℝ) ↔ D=G*k := by
  have gp : 0<(G:ℝ) := by exact_mod_cast g
  constructor
  · intro h
    have eq : s*(D:ℝ)=s*((G:ℝ)*(k:ℝ)) := by rw [←project,h]; ring
    have e := mul_left_cancel₀ sp.ne' eq
    exact_mod_cast e
  · intro h
    rw [h,Int.cast_mul] at project
    apply mul_left_cancel₀ gp.ne'
    calc (G:ℝ)*Z = s*((G:ℝ)*(k:ℝ)) := project
      _ = _ := by ring

theorem scaled_pos {G D : ℤ} {s Z : ℝ} (g : 0<G) (sp : 0<s)
    (project : (G:ℝ)*Z=s*(D:ℝ)) (zp : 0<Z) : 0<D := by
  have gp : 0<(G:ℝ) := by exact_mod_cast g
  by_contra! nonpos
  have le : (D:ℝ)≤0 := by exact_mod_cast nonpos
  have neg := mul_nonpos_of_nonneg_of_nonpos sp.le le
  rw [←project] at neg
  exact (mul_pos gp zp).not_ge neg

/-- The measured three-anchor profile agrees with the explicit integer
point in the original equilateral frame. Equality of ranges at three
noncollinear anchors identifies an actual point of the Euclidean plane. -/
theorem identify {x : ℕ→Plane} {s : ℝ} (sp : 0<s)
    (coreDist : ∀i j : Fin 7,sqDist (x i.val) (x j.val)=s*(core i.val j.val:ℝ))
    (p z : Plane) (same : ∀i : Fin 7,sqDist p (x i.val)=sqDist z (x i.val)) : p=z := by
  have g := Erdos132.FieldQuota.gram_difference (x 0) (x 1) (x 5) p z
  dsimp only at g
  rw [same 0,same 1,same 5,coreDist 0 1,coreDist 0 5,coreDist 1 5] at g
  norm_num [core,delta,vertex] at g
  by_contra ne
  have pos := Erdos132.PlanarGram.sqDist_pos ne
  nlinarith [mul_pos (sq_pos_of_pos sp) pos]

end Erdos132.ElevenHexMeasurements
#print axioms Erdos132.ElevenHexMeasurements.projected
#print axioms Erdos132.ElevenHexMeasurements.identify
