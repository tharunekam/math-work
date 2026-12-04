/-
SPDX-License-Identifier: Apache-2.0

A below-alphabet splitting witness produces online choices at marked
children. Its continuation is chosen *after* an actual child value has
been produced, from the rich set that guarantees this continuation.
-/
import W19MarkedForest

namespace W19ForestExtraction
open Ordinal W19FreedomProgram W19MarkedForest W19BoundedFreedom W19ShortlexFreedom

private def joinChild {A : Type} {n : ℕ} {S : Set (Tuple A (n+1))}
    (a : A) (u : row S a) : S := ⟨toLex (a,u.1),u.2⟩

private theorem pack_with_quota {R : Type} {i j : ℕ} (e : i = j) (p : Program R i)
    (P : List Token → R → Prop) (hp : ∀ ts r, p.Runs ts r → P ts r) :
    ∃ q : Program R j, ∀ ts r, q.Runs ts r → P ts r := by
  subst j
  exact ⟨p,hp⟩

/-- Build each required child from any rich set in the alphabet, and
assemble their programs into an actual tuple from S with that forest. -/
theorem forest_of_free {A : Type} [LinearOrder A] [WellFoundedLT A] {h : ℕ}
    (m : Model h A) (β : Ordinal.{0}) (n : ℕ) :
    ∀ (fs : List (Shape h)) (S : Set (Tuple A n)), Free β n fs.length S →
      (∀ c ∈ fs, ∀ J : Set A, β ≤ typeLT J → Builds m J c) → BuildsForest m S fs := by
  classical
  induction n with
  | zero =>
    intro fs S hf _
    cases fs with
    | nil =>
      obtain ⟨x,hx⟩ := (free_zero β 0 S).mp hf
      refine ⟨.done [] ⟨x,hx⟩, ?_⟩
      intro ts r hr
      cases hr
      exact .nil
    | cons c cs => exact hf.elim
  | succ n ih =>
    intro fs S hf sub
    cases fs with
    | nil =>
      obtain ⟨x,hx⟩ := (free_zero β (n+1) S).mp hf
      let tail := (tupleList (n+1) x).flatMap m.raw
      refine ⟨.done tail ⟨x,hx⟩, ?_⟩
      intro ts r hr
      cases hr
      exact forest_filler m _
    | cons c cs =>
      change (∃ a, Free β n (cs.length+1) (row S a)) ∨
        β ≤ typeLT {a : A | Free β n cs.length (row S a)} at hf
      rcases hf with ⟨a,ha⟩ | hJ
      · obtain ⟨p,hp⟩ := ih (c::cs) (row S a) ha sub
        let q := Program.map (joinChild (S := S) a) (Program.prepend (m.raw a) p)
        refine ⟨q,?_⟩
        intro ts r hr
        obtain ⟨u,hu,rfl⟩ := Program.runs_map hr
        obtain ⟨vs,hv,rfl⟩ := Program.runs_prepend hu
        exact Forest.skip (m.filler a) (hp vs u hv)
      · let J : Set A := {a | Free β n cs.length (row S a)}
        obtain ⟨pc,hpc⟩ := sub c (List.mem_cons_self) J hJ
        have rest (a : J) := ih cs (row S a.1) a.2 (fun c' hc' => sub c' (List.mem_cons_of_mem _ hc'))
        choose ps hps using rest
        let q := Program.bind pc (fun a => Program.map (joinChild (S := S) a.1) (ps a))
        apply pack_with_quota (p := q) (P := fun ts r => Forest m (tupleList (n+1) r.1) ts (c::cs))
          (show (cs.map (weight h)).sum + weight h c = ((c::cs).map (weight h)).sum by
            simp only [List.map_cons,List.sum_cons,Nat.add_comm])
        intro ts r hr
        obtain ⟨a,us,vs,hu,hv,rfl⟩ := Program.runs_bind hr
        obtain ⟨u,hr',rfl⟩ := Program.runs_map hv
        exact Forest.mark (hpc us a hu) (hps a vs u hr')

/-- Wrap the tuple-producing program into membership of the actual
shortlex word family; no isomorphic extension of that subset is made. -/
theorem builds_of_slice {A : Type} [LinearOrder A] [WellFoundedLT A] {h : ℕ}
    (m : Model h A) (S : Set (Word A)) (n : ℕ) (c : Shape h) (cs : List (Shape h))
    (hf : BuildsForest m (Word.slice S n) (c::cs)) : Builds (wordModel m) S (c::cs) := by
  obtain ⟨p,hp⟩ := hf
  let embed : Word.slice S n → S := fun x => ⟨⟨n,x.1⟩,x.2⟩
  refine ⟨Program.map embed p,?_⟩
  intro ts r hr
  obtain ⟨u,hu,rfl⟩ := Program.runs_map hr
  exact ⟨c::cs,hp ts u hu,rfl⟩

/-- Nonempty marked shapes over a natural word, using the true full-ω
threshold at the bottom level. -/
theorem builds_natural_word (S : Set (Word ℕ)) (c : Shape 0) (cs : List (Shape 0))
    (hlarge : (ω : Ordinal.{0}) ^ ((cs.length+1 : ℕ) : Ordinal.{0}) < typeLT S) :
    Builds (wordModel leafModel) S (c::cs) := by
  obtain ⟨n,hn⟩ := Word.natural_freedom S cs.length hlarge
  apply builds_of_slice leafModel S n c cs
  apply forest_of_free leafModel ω n (c::cs) _ hn
  intro d _ J hJ
  cases d
  exact builds_leaf J hJ

/-- The causal induction step for an arbitrary upper word layer. The
sub-builders may depend on the exact rich successor set J. -/
theorem builds_upper_word {A : Type} [LinearOrder A] [WellFoundedLT A]
    [Fact (2 ≤ typeLT A)] {h : ℕ} (m : Model h A) (a b : Ordinal.{0})
    (hA : typeLT A = ω ^ a) (hα : 1 < ω ^ a) (hβ : 1 < ω ^ b) (hβα : ω ^ b < ω ^ a)
    (hmul : IsPrincipal (· * ·) (ω ^ a)) (S : Set (Word A))
    (c : Shape h) (cs : List (Shape h)) (hlarge : (ω ^ a) ^ (cs.length+1) < typeLT S)
    (sub : ∀ d ∈ c::cs, ∀ J : Set A, ω ^ b ≤ typeLT J → Builds m J d) :
    Builds (wordModel m) S (c::cs) := by
  obtain ⟨n,hn⟩ := Word.bounded_freedom a b hA hα hβ hβα hmul S cs.length hlarge
  apply builds_of_slice m S n c cs
  exact forest_of_free m (ω ^ b) n (c::cs) _ hn sub

end W19ForestExtraction
