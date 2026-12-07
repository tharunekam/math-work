import ScarceColourCover
import MatchingEndpoints
import NineTenReduction

namespace Erdos132.NinePhysicalDeletion

open Finset Erdos132.PlanarGram Erdos132.RareEdgeDeletion
open Erdos132.DoubleMatchingSelection (endpoint)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

abbrev Edges := Finset (Plane × Plane)

structure Orientation (A : Finset Plane) (d : ℝ) (F : Edges) : Prop where
  size : F.card=pairMultiplicity A d
  directed : F ∪ F.image Prod.swap = A.offDiag.filter (fun p => dist p.1 p.2=d)

theorem oriented (A : Finset Plane) (d : ℝ) : ∃F,Orientation A d F := by
  obtain ⟨F,size,_,full⟩ := ScarceColourCover.orient A d
  exact ⟨F,size,full⟩

theorem Orientation.edge {A : Finset Plane} {d : ℝ} {F : Edges}
    (h : Orientation A d F) {e : Plane×Plane} (mem : e∈F) :
    e.1∈A ∧ e.2∈A ∧ e.1≠e.2 ∧ dist e.1 e.2=d := by
  have included : e∈F∪F.image Prod.swap := mem_union_left _ mem
  rw [h.directed] at included
  obtain ⟨endpoints,eq⟩ := mem_filter.mp included
  obtain ⟨x,y,ne⟩ := mem_offDiag.mp endpoints
  exact ⟨x,y,ne,eq⟩

theorem Orientation.cover {A : Finset Plane} {d : ℝ} {F : Edges} (h : Orientation A d F)
    {x y : Plane} (hx : x∈A) (hy : y∈A) (ne : x≠y) (eq : dist x y=d) :
    (x,y)∈F ∨ (y,x)∈F := by
  have included : (x,y)∈F ∪ F.image Prod.swap := by
    rw [h.directed]
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,ne⟩,eq⟩
  rcases mem_union.mp included with hit|back
  · exact Or.inl hit
  · obtain ⟨e,he,ev⟩ := mem_image.mp back
    have revert : e=(y,x) := by simpa using congrArg Prod.swap ev
    exact Or.inr (revert ▸ he)

theorem Orientation.supported {A : Finset Plane} {d : ℝ} {F : Edges}
    (h : Orientation A d F) : support F ⊆ A := by
  intro x hx
  rcases mem_union.mp hx with first|last
  · obtain ⟨e,he,rfl⟩ := mem_image.mp first
    exact (h.edge he).1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp last
    exact (h.edge he).2.1

/-- Restricting the chosen orientation to a physical subset controls its
official unoriented multiplicity, including when no edge survives. -/
theorem Orientation.restrict_bound {A : Finset Plane} {d : ℝ} {F : Edges}
    (h : Orientation A d F) (K : Finset Plane) (sub : K⊆A) :
    pairMultiplicity K d ≤ (F.filter (fun e => e.1∈K ∧ e.2∈K)).card := by
  let Q := F.filter (fun e => e.1∈K ∧ e.2∈K)
  let X := K.offDiag.filter (fun p => dist p.1 p.2=d)
  have inside : X ⊆ Q ∪ Q.image Prod.swap := by
    rintro ⟨x,y⟩ mem
    obtain ⟨edge,eq⟩ := mem_filter.mp mem
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    rcases h.cover (sub hx) (sub hy) ne eq with forward|back
    · exact mem_union_left _ (mem_filter.mpr ⟨forward,hx,hy⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨back,hy,hx⟩,rfl⟩)
  have count := (card_le_card inside).trans (card_union_le _ _)
  have swap : (Q.image Prod.swap).card ≤ Q.card := card_image_le
  change X.card/2≤Q.card
  omega

def Seven (A : Finset Plane) (absent isolated : ℝ) : Prop :=
  ∃ K ⊆ A, K.card=7 ∧ absent∉NineTenReduction.spectrum K ∧
    pairMultiplicity K isolated≤5 ∧
    ∃ w∈K,∀z∈K, w≠z → dist w z≠isolated

def Matching (A : Finset Plane) (red blue : ℝ) : Prop :=
  ∃ (R B : Edges) (D : Finset Plane), Orientation A red R ∧ Orientation A blue B ∧
    R.card=3 ∧ B.card=3 ∧ ¬Adjacent R ∧ ¬Adjacent B ∧
    D⊆A ∧ D.card=3 ∧ (A\D).card=6 ∧
    (∀e∈R,(e.1∈D ∧ e.2∈A\D) ∨ (e.2∈D ∧ e.1∈A\D)) ∧
    red∉NineTenReduction.spectrum (A\D) ∧ pairMultiplicity (A\D) blue≤1

private theorem real_seven {A : Finset Plane} {red blue : ℝ} {R B : Edges}
    (r : Orientation A red R) (b : Orientation A blue B) (raw : SevenCore A R B)
    (blueBound : B.card≤5) : Seven A red blue := by
  obtain ⟨K,sub,number,away,w,hw,isolated⟩ := raw
  refine ⟨K,sub,number,?_,?_,w,hw,?_⟩
  · rintro member
    obtain ⟨⟨x,y⟩,sites,eq⟩ := mem_image.mp member
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp sites
    rcases r.cover (sub hx) (sub hy) ne eq with forward|back
    · exact (away _ forward).elim (fun h => h hx) (fun h => h hy)
    · exact (away _ back).elim (fun h => h hy) (fun h => h hx)
  · exact (b.restrict_bound K sub).trans ((card_le_card (filter_subset _ B)).trans blueBound)
  · intro z hz ne eq
    rcases b.cover (sub hw) (sub hz) ne eq with forward|back
    · exact (isolated _ forward hw hz).1 rfl
    · exact (isolated _ back hz hw).2 rfl

private theorem pair_value {A : Finset Plane} {d : ℝ} {F : Edges} (f : Orientation A d F)
    {e : Plane×Plane} (he : e∈F) {x y : Plane} (ne : x≠y)
    (hx : endpoint x e) (hy : endpoint y e) : dist x y=d := by
  rcases hx with a|a <;> rcases hy with b|b
  · exact (ne (a.trans b.symm)).elim
  · simpa only [a,b] using (f.edge he).2.2.2
  · simpa only [a,b,dist_comm e.1 e.2] using (f.edge he).2.2.2
  · exact (ne (a.trans b.symm)).elim

/-- Two nonempty physical length classes of combined multiplicity at most
six reduce to a marked seven-site four-colour subset or the explicitly
controlled six-site subset of two three-edge matchings. -/
theorem physical_split (A : Finset Plane) (size : A.card=9) (red blue : ℝ)
    (diff : red≠blue) (rpos : 0<pairMultiplicity A red) (bpos : 0<pairMultiplicity A blue)
    (budget : pairMultiplicity A red+pairMultiplicity A blue≤6) :
    Seven A red blue ∨ Seven A blue red ∨ Matching A red blue := by
  obtain ⟨R,r⟩ := oriented A red
  obtain ⟨B,b⟩ := oriented A blue
  have rs := r.size
  have bs := b.size
  have rne : R.Nonempty := card_pos.mp (by omega)
  have bne : B.Nonempty := card_pos.mp (by omega)
  have simple : ∀e∈R∪B,e.1≠e.2 := by
    intro e he
    rcases mem_union.mp he with a|a
    · exact (r.edge a).2.2.1
    · exact (b.edge a).2.2.1
  rcases reduce A R B size rne bne (by omega) simple with seven|seven|⟨r3,b3,rm,bm⟩
  · exact Or.inl (real_seven r b seven (by omega))
  · exact Or.inr (Or.inl (real_seven b r seven (by omega)))
  · have separate : ∀e∈R,∀f∈B,∀x y : Plane,x≠y →
        endpoint x e → endpoint y e → endpoint x f → endpoint y f → False := by
      intro e he f hf x y xy xe ye xf yf
      exact diff ((pair_value r he xy xe ye).symm.trans (pair_value b hf xy xf yf))
    obtain ⟨D,sub,sz,old,cross,small⟩ := MatchingEndpoints.six_old A R B size r3 b3
      (fun _ h => (r.edge h).2.2.1) (fun _ h => (b.edge h).2.2.1)
      rm bm r.supported b.supported separate
    refine Or.inr (Or.inr ⟨R,B,D,r,b,r3,b3,rm,bm,sub,sz,old,cross,?_,
      (b.restrict_bound _ sdiff_subset).trans small⟩)
    rintro member
    obtain ⟨⟨x,y⟩,mem,eq⟩ := mem_image.mp member
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp mem
    obtain ⟨xa,xd⟩ := mem_sdiff.mp hx
    obtain ⟨ya,yd⟩ := mem_sdiff.mp hy
    rcases r.cover xa ya ne eq with a|a
    · rcases cross _ a with c|c
      · exact xd c.1
      · exact yd c.1
    · rcases cross _ a with c|c
      · exact yd c.1
      · exact xd c.1

end Erdos132.NinePhysicalDeletion
#print axioms Erdos132.NinePhysicalDeletion.oriented
#print axioms Erdos132.NinePhysicalDeletion.Orientation.restrict_bound
#print axioms Erdos132.NinePhysicalDeletion.physical_split
