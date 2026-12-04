import W19SmallRamsey
import W19PrincipalPartition

/-! In a triangle-free graph with no independent subset of the full
principal order type, deleting any specified finite list of neighborhoods
preserves that type in every full suborder. -/
namespace W19NeighborhoodPruning
open Ordinal Set
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem monoBound {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (f : X → Y) (hf : StrictMono f) :
    typeLT X ≤ typeLT Y := type_le_iff'.mpr ⟨⟨⟨f,hf.injective⟩,hf.lt_iff_lt⟩⟩

theorem delete_small {a : Ordinal.{u}} (hV : typeLT V = ω^a)
    (S : Set V) (hS : typeLT S = ω^a) (B : Set V) (hB : typeLT B < ω^a) :
    typeLT (S \ B : Set V) = ω^a := by
  let b : Set S := {x | x.val ∈ B}
  let intoB (x : b) : B := ⟨x.val.val,x.property⟩
  have hb : typeLT b < ω^a := (monoBound intoB (fun _ _ h => h)).trans_lt hB
  have hc := W19PrincipalPartition.type_compl_eq_of_small hS b hb
  let incl (x : (bᶜ : Set S)) : (S \ B : Set V) := ⟨x.val.val,x.val.property,x.property⟩
  apply le_antisymm ((type_set_le _).trans hV.le)
  exact hc.ge.trans (monoBound incl (fun _ _ h => h))

theorem small_neighborhood {a : Ordinal.{u}} (hV : typeLT V = ω^a)
    (g : SimpleGraph V) (htri : g.CliqueFree 3)
    (hn : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ ω^a) (v : V) :
    typeLT (g.neighborSet v) < ω^a :=
  lt_of_le_of_ne ((type_set_le _).trans hV.le)
    (hn _ (g.isIndepSet_neighborSet_of_triangleFree htri v))

def avoid (g : SimpleGraph V) (S : Set V) (v : Nat → V) : Nat → Set V
  | 0 => S
  | n+1 => avoid g S v n \ g.neighborSet (v n)

omit [LinearOrder V] [WellFoundedLT V] in
theorem mem_avoid (g : SimpleGraph V) (S : Set V) (v : Nat → V) (n : Nat) (x : V) :
    x ∈ avoid g S v n ↔ x ∈ S ∧ ∀ i < n, ¬g.Adj (v i) x := by
  induction n with
  | zero => simp [avoid]
  | succ n ih =>
    simp only [avoid, Set.mem_sdiff, ih, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨⟨hx,hh⟩,hl⟩
      refine ⟨hx,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hh _ hi
      · exact hl
    · rintro ⟨hx,hh⟩
      exact ⟨⟨hx,fun i hi => hh i (Nat.lt_succ_of_lt hi)⟩, hh n (Nat.lt_succ_self _)⟩

theorem full_avoid {a : Ordinal.{u}} (hV : typeLT V = ω^a) (g : SimpleGraph V)
    (htri : g.CliqueFree 3) (hn : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ ω^a)
    (S : Set V) (hS : typeLT S = ω^a) (v : Nat → V) (n : Nat) :
    typeLT (avoid g S v n) = ω^a := by
  induction n with
  | zero => exact hS
  | succ n ih => exact delete_small hV _ ih _ (small_neighborhood hV g htri hn (v n))

theorem full_avoid_above {a : Ordinal.{u}} (hV : typeLT V = ω^a) (g : SimpleGraph V)
    (htri : g.CliqueFree 3) (hn : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ ω^a)
    (S : Set V) (hS : typeLT S = ω^a) (v : Nat → V) (n : Nat)
    (z : V) (hz : typeLT (Set.Iic z) < ω^a) :
    typeLT (avoid g S v n \ Set.Iic z : Set V) = ω^a :=
  delete_small hV _ (full_avoid hV g htri hn S hS v n) _ hz

end W19NeighborhoodPruning
