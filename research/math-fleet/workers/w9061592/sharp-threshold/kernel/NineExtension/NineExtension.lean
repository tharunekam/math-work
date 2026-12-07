import EightGeometry

/-! Deduce the eight-point chord conclusion from the previously registered nine-point
convex-five signotope theorem. The only extra forbidden configuration is a four-cap. -/

open Finset

namespace EightPentagon.Extension

def packet (x y z w : Bool) : Prop :=
  (x=y ∧ y=z) ∨ (x=y ∧ z=w) ∨ (y=z ∧ z=w)

def signotope (n : ℕ) (o : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ a b c d, a<b → b<c → c<d → packet (o a b c) (o a b d) (o a c d) (o b c d)

def good (n : ℕ) (o : Fin n → Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a<b → b<c → c<d →
    o a b c=o a b d ∧ o a c d=o b c d

def nine : Prop :=
  ∀ o : Fin 9 → Fin 9 → Fin 9 → Bool, signotope 9 o →
    ∃ S : Finset (Fin 9), S.card=5 ∧ good 9 o S

private def shrink (a : Fin 9) : Fin 8 := ⟨min a.val 7, by omega⟩

def extend (o : Fin 8 → Fin 8 → Fin 8 → Bool) (a b c : Fin 9) : Bool :=
  if c.val<8 then o (shrink a) (shrink b) (shrink c) else false

private theorem shrink_lt {a b : Fin 9} (hab : a<b) (hb : b.val<8) : shrink a<shrink b := by
  change a.val<b.val at hab
  change min a.val 7 < min b.val 7
  omega

private theorem shrink_cast (a : Fin 8) : shrink a.castSucc=a := by
  apply Fin.ext
  change min a.val 7 = a.val
  have h := a.isLt
  omega

theorem extend_cast (o : Fin 8 → Fin 8 → Fin 8 → Bool) (a b c : Fin 8) :
    extend o a.castSucc b.castSucc c.castSucc=o a b c := by
  simp only [extend, Fin.val_castSucc, if_pos c.isLt, shrink_cast]

theorem extend_last (o : Fin 8 → Fin 8 → Fin 8 → Bool) (a b : Fin 9) :
    extend o a b (Fin.last 8)=false := rfl

theorem extend_signotope (o : Fin 8 → Fin 8 → Fin 8 → Bool) (h : signotope 8 o) :
    signotope 9 (extend o) := by
  intro a b c d ab bc cd
  by_cases dd : d.val<8
  · have bb : b.val<8 := lt_trans (show b.val<d.val from lt_trans bc cd) dd
    have cc : c.val<8 := lt_trans (show c.val<d.val from cd) dd
    simpa only [extend,if_pos cc,if_pos dd] using
      h (shrink a) (shrink b) (shrink c) (shrink d)
        (shrink_lt ab bb) (shrink_lt bc cc) (shrink_lt cd dd)
  · exact Or.inr (Or.inr ⟨by simp only [extend,if_neg dd],by simp only [extend,if_neg dd]⟩)

private theorem old_sites (S : Finset (Fin 9)) :
    let C := (Finset.univ : Finset (Fin 8)).filter (fun a => a.castSucc∈S)
    C.card=(S.erase (Fin.last 8)).card := by
  classical
  dsimp only
  let C := (Finset.univ : Finset (Fin 8)).filter (fun a => a.castSucc∈S)
  have e : C.image Fin.castSucc=S.erase (Fin.last 8) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne,(Finset.mem_filter.mp hi).2⟩
    · intro hp
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
      have lt : p.val<8 := by
        by_contra! big
        have hv := p.isLt
        apply ne
        apply Fin.ext
        change p.val=8
        omega
      let i : Fin 8 := ⟨p.val,lt⟩
      have eqp : i.castSucc=p := Fin.ext rfl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,eqp.symm ▸ mem⟩,eqp⟩
  change C.card=_
  rw [←e]
  have inj : Function.Injective (Fin.castSucc : Fin 8 → Fin 9) := by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin 9 => x.val) h)
  exact (Finset.card_image_of_injective C inj).symm

/-- The five-cup hypothesis of the registered eight-point statement is unnecessary. -/
theorem eight_of_nine (h9 : nine) (o : Fin 8 → Fin 8 → Fin 8 → Bool) (h : signotope 8 o)
    (nocap : ¬∃ D : Finset (Fin 8), D.card=4 ∧
      ∀ i∈D, ∀ j∈D, ∀ k∈D, i<j → j<k → o i j k=false) :
    ∃ C : Finset (Fin 8), C.card=5 ∧ ∀ j∈C,
      ¬((∃ i∈C, ∃ k∈C, i<j ∧ j<k ∧ o i j k=false) ∧
        (∃ a∈C, ∃ c∈C, a<j ∧ j<c ∧ o a j c=true)) := by
  classical
  obtain ⟨S,hS,g⟩ := h9 (extend o) (extend_signotope o h)
  let C := (Finset.univ : Finset (Fin 8)).filter (fun a => a.castSucc∈S)
  have mem {p : Fin 8} (hp : p∈C) : p.castSucc∈S := (Finset.mem_filter.mp hp).2
  have hc : C.card=(S.erase (Fin.last 8)).card := old_sites S
  by_cases last : Fin.last 8 ∈ S
  · exfalso
    apply nocap
    refine ⟨C,?_,?_⟩
    · rw [hc,Finset.card_erase_of_mem last,hS]
    · intro i hi j hj k hk ij jk
      have z := (g _ (mem hi) _ (mem hj) _ (mem hk) _ last ij jk (Fin.castSucc_lt_last k)).1
      simpa only [extend_cast,extend_last] using z
  · refine ⟨C,?_,EightPentagon.chord_consistency o C ?_⟩
    · have es : S.erase (Fin.last 8)=S := by
        ext p
        simp only [Finset.mem_erase]
        exact ⟨And.right,fun hp => ⟨fun e => last (e ▸ hp),hp⟩⟩
      rwa [hc,es]
    · intro a ha b hb c hh d hd ab bc cd
      have z := g _ (mem ha) _ (mem hb) _ (mem hh) _ (mem hd) ab bc cd
      simpa only [extend_cast] using z

end EightPentagon.Extension

#print axioms EightPentagon.Extension.eight_of_nine
