import FieldExceptionalMeasured
import FieldExceptionalRadii
import CoverageEmbedding

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PatternRestriction (Realizable)
open Erdos132.Coverage (packed)
open Erdos132.FieldTables

def leafColour {n k : Nat} [NeZero k] (word : Nat) (i j : Fin n) : Fin k :=
  ⟨smallEdge n word i.val j.val % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- An octal edge word cannot occur with distinct positive squared radii. -/
def Impossible (n k word : Nat) [NeZero k] : Prop :=
  ∀ (p : Fin n ↪ Plane) (v : Fin k → ℝ), Function.Injective v → (∀ a, 0 < v a) →
    (∀ i j, i<j → sqDist (p i) (p j)=v (leafColour word i j)) → False

theorem impossible_blocks {A n x R} (ctx : ElevenCoreContext A n x R)
    {d : Diagram} (f : Fin d.size ↪ Plane) (actual : Actual d f R)
    {s : Leaf} [NeZero s.k] (fits : Fits d s) (excluded : Impossible s.n s.k s.word) : False := by
  let j : Fin s.n ↪ Fin d.size :=
    ⟨fun i => ⟨s.site i.val,fits.1 i⟩,fun a b eq => fits.2.1 a b (congrArg Fin.val eq)⟩
  let q : Fin s.k → Fin 5 := fun a => ⟨s.colour a.val, fits.2.2.1 a⟩
  have qi : Function.Injective q := fun a b h => fits.2.2.2.1 a b (congrArg Fin.val h)
  apply excluded (j.trans f) (fun a => (R (q a).val)^2) ((five_injective ctx).comp qi)
    (fun a => pow_pos (radius_positive ctx (q a)) 2)
  intro a b ab
  change sqDist (f (j a)) (f (j b)) = (R (s.colour (smallEdge s.n s.word a.val b.val % s.k)))^2
  rw [actual _ _ (fun h => ab.ne (j.injective h))]
  exact congrArg (fun t => (R t)^2) (fits.2.2.2.2 a b ab)

/-- The unused positions of the catalogue's four-colour palette receive negative values. -/
noncomputable def extendPalette {k : Nat} (v : Fin k → ℝ) (c : Fin 4) : ℝ :=
  if h : c.val < k then v ⟨c.val,h⟩ else -((c.val : ℝ)+1)

theorem extendPalette_injective {k : Nat} (v : Fin k → ℝ)
    (inj : Function.Injective v) (pos : ∀ a, 0 < v a) : Function.Injective (extendPalette v) := by
  intro a b same
  by_cases ha : a.val < k
  · by_cases hb : b.val < k
    · simp only [extendPalette,dif_pos ha,dif_pos hb] at same
      exact Fin.ext (congrArg Fin.val (inj same))
    · simp only [extendPalette,dif_pos ha,dif_neg hb] at same
      have hp := pos (⟨a.val,ha⟩ : Fin k)
      have nonneg : 0 ≤ (b.val : ℝ) := Nat.cast_nonneg _
      linarith
  · by_cases hb : b.val < k
    · simp only [extendPalette,dif_neg ha,dif_pos hb] at same
      have hp := pos (⟨b.val,hb⟩ : Fin k)
      have nonneg : 0 ≤ (a.val : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [extendPalette,dif_neg ha,dif_neg hb] at same
      have casts : (a.val : ℝ) = (b.val : ℝ) := by linarith
      apply Fin.ext
      exact_mod_cast casts

/-- Match only the edge digits above the diagonal. The two encodings use different radices. -/
theorem impossible_of_catalogue {n k : Nat} [NeZero k] (word code : Nat)
    (same : ∀ a b : Fin n, a<b → (packed n code a b).val=(leafColour (k:=k) word a b).val)
    (denied : ¬Realizable (packed n code)) : Impossible n k word := by
  intro p v inj pos edge
  apply denied
  refine ⟨p,extendPalette v,p.injective,extendPalette_injective v inj pos,?_⟩
  intro a b ab
  let c := packed n code a b
  let j := leafColour (k:=k) word a b
  have matchDigit : c.val=j.val := same a b ab
  have used : c.val<k := matchDigit.trans_lt j.isLt
  have eq : (⟨c.val,used⟩ : Fin k)=j := Fin.ext matchDigit
  change sqDist (p a) (p b)=extendPalette v c
  rw [extendPalette,dif_pos used,eq]
  exact edge a b ab

end Erdos132.FieldTables.Exceptional.Leaves
#print axioms Erdos132.FieldTables.Exceptional.Leaves.impossible_blocks
#print axioms Erdos132.FieldTables.Exceptional.Leaves.impossible_of_catalogue
