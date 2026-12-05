import CoreEmbedding
import CoreParity

namespace Ramsey552.FullCoreCount
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CloudContraction Ramsey552.CoreEmbedding Ramsey552.CoreParity

variable {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)

private theorem inhabitedCloud (i : U G start) :
    Nonempty (Ports G start i) ∧ Nonempty (Dummies G start i) := by
  classical
  have hu := i.property
  unfold kind at hu
  split at hu
  · rename_i h
    split at hu
    · rename_i j
      obtain ⟨p,hp,_⟩ := h
      obtain ⟨q,hq,_⟩ := j
      exact ⟨⟨⟨p,hp⟩⟩,⟨⟨q,hq⟩⟩⟩
    · contradiction
  · contradiction

abbrev Lists := Fibres (Ports G start) (Dummies G start) (Leaves G start)

def residualList (F : Lists G start) (K : List (U G start)) : List (Live (target G start)) :=
  (tokensOver F K).map (embed G start)

/-- A duplicate-free list of base component vertices yields a
duplicate-free list of the corresponding full residual gadget tokens. -/
theorem residualUnique (F : Lists G start) (K : List (U G start)) (h : K.Nodup) :
    (residualList G start F K).Nodup := by
  apply List.pairwise_map.mpr
  exact (tokensUnique F K h).imp (fun {a b} ne eq => ne (embedInjective G start a b eq))

/-- Over an original U crossing component K, the token list enumerates
exactly the vertices of the same component in the entire induced residual
graph, including all and only its T pendants. -/
theorem residualMembership (F : Lists G start) (K : List (U G start)) (x : Core G start)
    (component : ∀ i, i ∈ K ↔ Walk (fun a b => ∃ p q, crossing G start a b p q) x.1 i)
    (z : Live (target G start)) :
    z ∈ residualList G start F K ↔
      Walk (Residual G (target G start)) (embed G start x) z := by
  classical
  let p₀ := fun i => Classical.choice (inhabitedCloud G start i).1
  let q₀ := fun i => Classical.choice (inhabitedCloud G start i).2
  have members (v : Core G start) :=
    actualComponent F p₀ q₀ (attach G start) (crossing G start) x v K component
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    rw [←eq]
    exact (fullReachability G start x v).mpr ((members v).mp hv)
  · intro h
    obtain ⟨v,eq,path⟩ := liftWalk G start x h
    exact List.mem_map.mpr ⟨v,(members v).mpr path,eq⟩

/-- Its full residual population is odd precisely with the parity of
the demand sum and the number of crossing T-side pendant tokens. -/
theorem residualParity (F : Lists G start) (f : U G start → Nat)
    (dummies : ∀ i, (F.dummies i).length + f i = (F.ports i).length) (K : List (U G start)) :
    (residualList G start F K).length % 2 =
      (K.map (fun i => f i + (F.leaves i).length)).sum % 2 := by
  simpa only [residualList,List.length_map] using componentParity F f dummies K

#print axioms residualUnique
#print axioms residualMembership
#print axioms residualParity
end Ramsey552.FullCoreCount
