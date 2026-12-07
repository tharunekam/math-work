module
prelude
public import GapTranslateFibres
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Erdos41.ExactGapCounting
open ListTripleBridge

/-- The incidences that do not cancel the original lower endpoint. -/
def proper (T G : Finset Nat) (z : Nat → Nat) : Finset (Nat × Nat) :=
  (T ×ˢ G).filter fun r => r.1 ≠ z r.2

/-- One record per unordered pair of selected upper endpoints in T having the same origin. -/
def flips (T G : Finset Nat) (z : Nat → Nat) : Finset (Nat × Nat) :=
  (G ×ˢ G).filter fun r => r.1 < r.2 ∧ z r.1 = z r.2 ∧
    z r.1+r.1 ∈ T ∧ z r.2+r.2 ∈ T

def mark (z : Nat → Nat) (p : Nat × Nat) : Nat × Nat := (z p.2+p.2,p.1)

def value (r : Nat × Nat) : Nat := r.1+r.2

private theorem proper_mem {T G : Finset Nat} {z : Nat → Nat} {x d : Nat} :
    (x,d) ∈ proper T G z ↔ x ∈ T ∧ d ∈ G ∧ x ≠ z d := by
  simp [proper, and_assoc]

private theorem flips_mem {T G : Finset Nat} {z : Nat → Nat} {d e : Nat} :
    (d,e) ∈ flips T G z ↔ d ∈ G ∧ e ∈ G ∧ d<e ∧ z d=z e ∧
      z d+d ∈ T ∧ z e+e ∈ T := by
  simp [flips, and_assoc]

/-- Every proper output has one representative plus one extra for each reversed pair of upper
endpoints. This identity accommodates arbitrary unordered palettes and arbitrary finite anchors. -/
theorem card_identity (P : Nat → Prop) (b3 : Unique P) (T G : Finset Nat) (z : Nat → Nat)
    (old : ∀ x ∈ T, P x) (edges : ∀ d ∈ G, 0<d ∧ P (z d) ∧ P (z d+d)) :
    (proper T G z).card = ((proper T G z).image value).card + (flips T G z).card := by
  classical
  let S := proper T G z
  let M := flips T G z
  let E := M.image (mark z)
  let C := S \ E
  have image_inj : Set.InjOn (mark z) (M : Set _) := by
    rintro ⟨d,e⟩ a ⟨f,g⟩ b eq
    obtain ⟨_,_,_,de,_,_⟩ := flips_mem.mp a
    obtain ⟨_,_,_,fg,_,_⟩ := flips_mem.mp b
    have a := congrArg Prod.snd eq
    change d=f at a
    have b := congrArg Prod.fst eq
    change z e+e=z g+g at b
    subst f
    have eg : e=g := by omega
    subst g
    rfl
  have sub : E ⊆ S := by
    intro r hr
    obtain ⟨⟨d,e⟩,hm,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hd,he,lt,base,_,hi⟩ := flips_mem.mp hm
    apply proper_mem.mpr
    exact ⟨hi,hd,by change z e+e ≠ z d; omega⟩
  have big {x d : Nat} (hr : (x,d) ∈ E) : z d+d<x := by
    obtain ⟨⟨f,g⟩,hm,equal⟩ := Finset.mem_image.mp hr
    obtain ⟨_,_,lt,read,_,_⟩ := flips_mem.mp hm
    have one := congrArg Prod.fst equal
    have two := congrArg Prod.snd equal
    change z g+g=x at one
    change f=d at two
    subst d
    omega
  have keep_values : C.image value = S.image value := by
    apply Finset.Subset.antisymm
    · exact Finset.image_mono value Finset.sdiff_subset
    · intro v hv
      obtain ⟨⟨x,d⟩,hr,rfl⟩ := Finset.mem_image.mp hv
      by_cases extra : (x,d) ∈ E
      · obtain ⟨⟨f,g⟩,hm,eq⟩ := Finset.mem_image.mp extra
        obtain ⟨hf,hg,lt,base,tf,tg⟩ := flips_mem.mp hm
        have one := congrArg Prod.fst eq
        have two := congrArg Prod.snd eq
        change z g+g=x at one
        change f=d at two
        subst d
        have positive := (edges f hf).1
        have keep : (z f+f,g) ∈ C := by
          refine Finset.mem_sdiff.mpr ⟨proper_mem.mpr ⟨tf,hg,by omega⟩,?_⟩
          intro bad
          have impossible := big bad
          omega
        exact Finset.mem_image.mpr ⟨(z f+f,g),keep,by dsimp [value]; omega⟩
      · exact Finset.mem_image.mpr ⟨(x,d),Finset.mem_sdiff.mpr ⟨hr,extra⟩,rfl⟩
  have keep_inj : Set.InjOn value (C : Set _) := by
    rintro ⟨x,d⟩ first ⟨y,e⟩ second eq
    obtain ⟨r,nr⟩ := Finset.mem_sdiff.mp first
    obtain ⟨s,ns⟩ := Finset.mem_sdiff.mp second
    obtain ⟨xt,dg,xn⟩ := proper_mem.mp r
    obtain ⟨yt,eg,yn⟩ := proper_mem.mp s
    obtain ⟨dp,za,da⟩ := edges d dg
    obtain ⟨ep,wa,ea⟩ := edges e eg
    obtain ⟨base,same | swap⟩ := (GapTranslateFibres.collision b3 (old x xt) (old y yt)
      za wa da ea dp ep xn yn).mp eq
    · exact Prod.ext same.1 same.2
    · rcases Nat.lt_trichotomy d e with lt | equal | gt
      · have m : (d,e) ∈ M := flips_mem.mpr ⟨dg,eg,lt,base,swap.2 ▸ yt,swap.1 ▸ xt⟩
        exact False.elim (nr (Finset.mem_image.mpr ⟨(d,e),m,Prod.ext swap.1.symm rfl⟩))
      · exact Prod.ext (by omega) equal
      · have m : (e,d) ∈ M := flips_mem.mpr ⟨eg,dg,gt,base.symm,swap.1 ▸ xt,swap.2 ▸ yt⟩
        exact False.elim (ns (Finset.mem_image.mpr ⟨(e,d),m,Prod.ext swap.2.symm rfl⟩))
  have cCard := Finset.card_image_of_injOn keep_inj
  have eCard := Finset.card_image_of_injOn image_inj
  have split := Finset.card_sdiff_add_card_eq_card sub
  rw [keep_values] at cCard
  change S.card = (S.image value).card + M.card
  change E.card = M.card at eCard
  change C.card + E.card = S.card at split
  omega

end Erdos41.ExactGapCounting
#print axioms Erdos41.ExactGapCounting.card_identity
