import AntipodalUpperRanks

namespace PinnedPencils.AntipodalUpperRanks
open Finset Erdos132.PlanarGram
open scoped Classical

/-- The squared distances to two opposite sites sum to a constant. Thus
any pinned length below a shell radius is paired with a larger pinned
length by a map depending only on the length. -/
theorem spectrum_le_twice_upper (A C : Finset Plane) (subset : C⊆A)
    {o v : Plane} (different : v≠o) (r : ℝ)
    (shell : ∀x∈C,dist x o=r) (closed : ∀x∈C,opposite o x∈C) :
    (C.image (fun x=>dist x v)).card≤2*((A.image (fun x=>dist x v)).filter (r<·)).card := by
  classical
  let D := (A.image (fun x=>dist x v)).filter (r<·)
  let flip (s : ℝ) := Real.sqrt (2*r^2+2*(dist v o)^2-s^2)
  have cover : C.image (fun x=>dist x v) ⊆ D∪D.image flip := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    rcases one_long different (shell x hx) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ (subset hx),h⟩)
    · have pair := square_pair o v x
      rw [shell x hx] at pair
      have rad : 2*r^2+2*(dist v o)^2-(dist (opposite o x) v)^2=(dist x v)^2 := by
        linarith only [pair]
      refine mem_union_right _ (mem_image.mpr ⟨dist (opposite o x) v,?_,?_⟩)
      · exact mem_filter.mpr ⟨mem_image_of_mem _ (subset (closed x hx)),h⟩
      · simp only [flip,rad,Real.sqrt_sq dist_nonneg]
  have u := (card_le_card cover).trans (card_union_le D (D.image flip))
  have img : (D.image flip).card≤D.card := card_image_le
  change (C.image (fun x=>dist x v)).card≤2*D.card
  omega

noncomputable def ties {α β : Type*} (C : Finset α) (f : α→β) :=
  C.offDiag.filter (fun e=>f e.1=f e.2)

/-- Any map with small image on C forces ordered, distinct input pairs
with equal value. The inequality is exact when all fibres have size ≤2. -/
theorem ties_budget {α β : Type*} [Inhabited α] (C : Finset α) (f : α→β) :
    2*C.card ≤ 2*(C.image f).card+(ties C f).card := by
  classical
  let D := C.image f
  let rep (d : β) : α := if hd : d∈D then (mem_image.mp hd).choose else default
  have spec (d : β) (hd : d∈D) : rep d∈C ∧ f (rep d)=d := by
    simpa only [rep,dif_pos hd] using (mem_image.mp hd).choose_spec
  let R := D.image rep
  let U := C\R
  let F := U.image (fun x=>(x,rep (f x)))
  let G := U.image (fun x=>(rep (f x),x))
  have inR {x : α} (hx : x∈C) : rep (f x)∈R := mem_image_of_mem _ (mem_image_of_mem _ hx)
  have inC : R⊆C := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact (spec d hd).1
  have edge {x : α} (hx : x∈U) :
      (x,rep (f x))∈ties C f ∧ (rep (f x),x)∈ties C f := by
    obtain ⟨xc,xr⟩ := mem_sdiff.mp hx
    have h := spec (f x) (mem_image_of_mem _ xc)
    have ne : x≠rep (f x) := fun eq=>xr (Eq.mpr (congrArg (fun z=>z∈R) eq) (inR xc))
    exact ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨xc,h.1,ne⟩,h.2.symm⟩,
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1,xc,Ne.symm ne⟩,h.2⟩⟩
  have sub : F∪G⊆ties C f := by
    intro p hp
    rcases mem_union.mp hp with hf|hg
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
      exact (edge hx).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      exact (edge hx).2
  have disjoint : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,eq⟩ := mem_image.mp hq
    have same : rep (f y)=x := congrArg Prod.fst eq
    exact (mem_sdiff.mp hx).2 (same ▸ inR (mem_sdiff.mp hy).1)
  have left : F.card=U.card :=
    card_image_of_injective _ (fun _ _ eq=>congrArg Prod.fst eq)
  have right : G.card=U.card :=
    card_image_of_injective _ (fun _ _ eq=>congrArg Prod.snd eq)
  have budget := card_le_card sub
  rw [card_union_of_disjoint disjoint,left,right] at budget
  have remaining : U.card=C.card-R.card := card_sdiff_of_subset inC
  have reps : R.card≤D.card := card_image_le
  change 2*C.card≤2*D.card+(ties C f).card
  omega

/-- Determinant of the two oriented lines from the shell centre. -/
noncomputable def axisDet (o v w : Plane) : ℝ :=
  (v 0-o 0)*(w 1-o 1)-(v 1-o 1)*(w 0-o 0)

private theorem unique_bisector {o v w x y : Plane}
    (independent : axisDet o v w≠0) (atO : dist x o=dist y o)
    (atV : dist x v=dist y v) (atW : dist x w=dist y w) : x=y := by
  have row (u : Plane) (eq : dist x u=dist y u) :
      (u 0-o 0)*(x 0-y 0)+(u 1-o 1)*(x 1-y 1)=0 := by
    have a : sqDist x o=sqDist y o := congrArg (fun d : ℝ=>d^2) atO
    have b : sqDist x u=sqDist y u := congrArg (fun d : ℝ=>d^2) eq
    simp only [sqDist_coords] at a b
    nlinarith only [a,b]
  have V := row v atV
  have W := row w atW
  have horiz : axisDet o v w*(x 0-y 0)=0 := by
    unfold axisDet
    linear_combination (w 1-o 1)*V-(v 1-o 1)*W
  have vert : axisDet o v w*(x 1-y 1)=0 := by
    unfold axisDet
    linear_combination (v 0-o 0)*W-(w 0-o 0)*V
  have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp horiz).resolve_left independent)
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp vert).resolve_left independent)
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Different lines through o can each account for a disjoint group of
tied shell pairs. This bounds the number of locally upper-ranked
competitors with different directions from o. -/
theorem independent_competitors (A C W : Finset Plane) (subset : C⊆A) (o : Plane) (r : ℝ)
    (shell : ∀x∈C,dist x o=r) (closed : ∀x∈C,opposite o x∈C)
    (different : ∀v∈W,v≠o) (independent : ∀v∈W,∀w∈W,v≠w→axisDet o v w≠0)
    (K : ℕ) (upper : ∀v∈W,∃s≤r,((A.image (fun x=>dist x v)).filter (s<·)).card<K) :
    W.card*(2*(C.card-2*(K-1)))≤C.offDiag.card := by
  classical
  let E (v : Plane) := ties C (fun x=>dist x v)
  have row (v : Plane) (hv : v∈W) : 2*(C.card-2*(K-1))≤(E v).card := by
    obtain ⟨s,small,rank⟩ := upper v hv
    have sub : (A.image (fun x=>dist x v)).filter (r<·) ⊆
        (A.image (fun x=>dist x v)).filter (s<·) := by
      intro d hd
      obtain ⟨hit,lt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hit,small.trans_lt lt⟩
    have level := (card_le_card sub).trans_lt rank
    have count := spectrum_le_twice_upper A C subset (different v hv) r shell closed
    have budget := ties_budget C (fun x=>dist x v)
    change 2*(C.card-2*(K-1))≤(ties C (fun x=>dist x v)).card
    omega
  have column (e : Plane×Plane) (he : e∈C.offDiag) :
      (W.filter (fun w=>dist e.1 w=dist e.2 w)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    obtain ⟨vW,eqV⟩ := mem_filter.mp hv
    obtain ⟨wW,eqW⟩ := mem_filter.mp hw
    obtain ⟨xc,yc,ne⟩ := mem_offDiag.mp he
    by_contra vw
    exact ne (unique_bisector (independent v vW w wW vw) ((shell _ xc).trans (shell _ yc).symm) eqV eqW)
  calc
    _ = ∑ _w ∈ W, 2*(C.card-2*(K-1)) := by simp
    _ ≤ ∑ w ∈ W,(E w).card := sum_le_sum row
    _ = ∑ w ∈ W,∑ e ∈ C.offDiag,if dist e.1 w=dist e.2 w then (1:ℕ) else 0 :=
      sum_congr rfl (fun w _=>(sum_boole _ _).symm)
    _ = ∑ e ∈ C.offDiag,∑ w ∈ W,if dist e.1 w=dist e.2 w then (1:ℕ) else 0 := sum_comm
    _ = ∑ e ∈ C.offDiag,(W.filter (fun w=>dist e.1 w=dist e.2 w)).card :=
      sum_congr rfl (fun e _=>sum_boole _ _)
    _ ≤ ∑ _e ∈ C.offDiag,1 := sum_le_sum column
    _ = _ := by simp

end PinnedPencils.AntipodalUpperRanks
#print axioms PinnedPencils.AntipodalUpperRanks.spectrum_le_twice_upper
#print axioms PinnedPencils.AntipodalUpperRanks.ties_budget
#print axioms PinnedPencils.AntipodalUpperRanks.independent_competitors
