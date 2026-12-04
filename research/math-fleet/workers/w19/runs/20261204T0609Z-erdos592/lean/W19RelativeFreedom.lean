/-
SPDX-License-Identifier: Apache-2.0
Exact rich branching on an actual relative-trie leaf family. At a thin
structural node only one fixed child is chosen; no natural limit index
becomes a physical lower-alphabet symbol.
-/
import W19RelativeFibers
import W19ForestExtraction
namespace W19RelativeFreedom
open Ordinal Set W19RelativeTree W19RelativeFibers W19MarkedForest W19FreedomProgram

abbrev wideRow {A : Type} {f : A → Tree A} (S : Set (Leaf (.wide f))) (i : A) : Set (Leaf (f i)) :=
  {x | ofWide i x ∈ S}
abbrev thinRow {A : Type} {f : ℕ → Tree A} (S : Set (Leaf (.thin f))) (i : ℕ) : Set (Leaf (f i)) :=
  {x | ofThin i x ∈ S}

def Free {A : Type} [LinearOrder A] [WellFoundedLT A] (β : Ordinal.{0}) :
    (t : Tree A) → ℕ → Set (Leaf t) → Prop
  | _, 0, S => S.Nonempty
  | .empty, _+1, _ => False
  | .leaf, _+1, _ => False
  | .wide f, k+1, S => (∃ i, Free β (f i) (k+1) (wideRow S i)) ∨
      β ≤ typeLT {i : A | Free β (f i) k (wideRow S i)}
  | .thin f, k+1, S => ∃ i, Free β (f i) (k+1) (thinRow S i)

theorem free_zero {A : Type} [LinearOrder A] [WellFoundedLT A] (β : Ordinal.{0}) (t : Tree A)
    (S : Set (Leaf t)) : Free β t 0 S ↔ S.Nonempty := by cases t <;> rfl

def ProgramFor {A : Type} {h : ℕ} (m : Model h A) (t : Tree A)
    (S : Set (Leaf t)) (fs : List (Shape h)) : Prop :=
  ∃ p : Program S ((fs.map (weight h)).sum), ∀ ts r, p.Runs ts r → Forest m (symbols t r.1) ts fs

private theorem zeroProgram {A : Type} {h : ℕ} (m : Model h A) (t : Tree A)
    (S : Set (Leaf t)) (hS : S.Nonempty) : ProgramFor m t S [] := by
  obtain ⟨x,hx⟩ := hS
  refine ⟨.done ((symbols t x).flatMap m.raw) ⟨x,hx⟩,?_⟩
  intro ts r hr
  cases hr
  exact forest_filler _ _

private theorem pack {R : Type} {i j : ℕ} (eq : i=j) (p : Program R i)
    (P : List Token → R → Prop) (hp : ∀ ts r,p.Runs ts r → P ts r) :
    ∃ q : Program R j, ∀ ts r,q.Runs ts r → P ts r := by
  subst j
  exact ⟨p,hp⟩

theorem program_of_free {A : Type} [LinearOrder A] [WellFoundedLT A] {h : ℕ}
    (m : Model h A) (β : Ordinal.{0}) (t : Tree A) :
    ∀ (fs : List (Shape h)) (S : Set (Leaf t)), Free β t fs.length S →
    (∀ c ∈ fs, ∀ J : Set A, β ≤ typeLT J → Builds m J c) → ProgramFor m t S fs := by
  classical
  induction t with
  | empty =>
    intro fs S hf _
    cases fs with
    | nil => exact zeroProgram m _ S ((free_zero β _ _).mp hf)
    | cons => exact hf.elim
  | leaf =>
    intro fs S hf _
    cases fs with
    | nil => exact zeroProgram m _ S ((free_zero β _ _).mp hf)
    | cons => exact hf.elim
  | thin f ih =>
    intro fs S hf sub
    cases fs with
    | nil => exact zeroProgram m _ S ((free_zero β _ _).mp hf)
    | cons c cs =>
      obtain ⟨i,hi⟩ := hf
      obtain ⟨p,hp⟩ := ih i (c::cs) (thinRow S i) hi sub
      let emb : thinRow S i → S := fun x => ⟨ofThin i x.1,x.2⟩
      refine ⟨p.map emb,?_⟩
      intro ts r hr
      obtain ⟨u,hu,rfl⟩ := Program.runs_map hr
      exact hp _ _ hu
  | wide f ih =>
    intro fs S hf sub
    cases fs with
    | nil => exact zeroProgram m _ S ((free_zero β _ _).mp hf)
    | cons c cs =>
      let incl (i : A) : wideRow S i → S := fun x => ⟨ofWide i x.1,x.2⟩
      rcases hf with ⟨i,hi⟩ | hJ
      · obtain ⟨p,hp⟩ := ih i (c::cs) (wideRow S i) hi sub
        refine ⟨(p.map (incl i)).prepend (m.raw i),?_⟩
        intro ts r hr
        obtain ⟨us,hu,rfl⟩ := Program.runs_prepend hr
        obtain ⟨u,hchild,rfl⟩ := Program.runs_map hu
        exact Forest.skip (m.filler i) (hp _ _ hchild)
      · let J : Set A := {i | Free β (f i) cs.length (wideRow S i)}
        obtain ⟨pc,hpc⟩ := sub c List.mem_cons_self J hJ
        have rest (a : J) := ih a.1 cs (wideRow S a.1) a.2 (fun c' hc' => sub c' (List.mem_cons_of_mem _ hc'))
        choose ps hps using rest
        let q := Program.bind pc (fun a => Program.map (incl a.1) (ps a))
        apply pack (p := q) (P := fun ts r => Forest m (symbols (.wide f) r.1) ts (c::cs))
          (show (cs.map (weight h)).sum + weight h c = ((c::cs).map (weight h)).sum by
            simp only [List.map_cons,List.sum_cons,Nat.add_comm])
        intro ts r hr
        obtain ⟨a,us,vs,hu,hv,rfl⟩ := Program.runs_bind hr
        obtain ⟨u,hu',rfl⟩ := Program.runs_map hv
        exact Forest.mark (hpc us a hu) (hps a vs u hu')

end W19RelativeFreedom
