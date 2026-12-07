import PencilExposedSites
import RobustPencilEdges
import ExposedPeelVertex

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Erdos132.RobustPencilIncidence (two_frequent_of_centre_excess two_radii)

private theorem restrict_top {A Q : Finset Plane} {d : ℝ} {K : ℕ}
    (sub : Q⊆A) (present : d∈lengths Q) (topA : d∈top K (lengths A)) :
    d∈top K (lengths Q) := by
  classical
  have inc : (lengths Q).filter (d<·) ⊆ (lengths A).filter (d<·) := by
    intro r hr
    obtain ⟨pr,lt⟩ := mem_filter.mp hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp pr
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp hz
    exact mem_filter.mpr ⟨length_mem (sub x) (sub y) ne,lt⟩
  exact mem_top.mpr ⟨present,lt_of_le_of_lt (card_le_card inc) (mem_top.mp topA).2⟩

/-- Two distinct frequent upper-ranked lengths share the same small angular
support away from the deleted sites and the specified exposed vertex. -/
theorem shallow_two_row_support (A Q : Finset Plane) (sub : Q⊆A) (o : Plane)
    (size : 3≤Q.card) (exposed : IsExposed ℝ (Q : Set Plane) {o})
    (enough : (rareDistances A).card+2≤(lengths A).card) :
    ∃d e : ℝ,d∈top ((rareDistances A).card+2) (lengths A) ∧
      e∈top ((rareDistances A).card+2) (lengths A) ∧ d≠e ∧
      A.card<pairMultiplicity A d ∧ A.card<pairMultiplicity A e ∧
      ∃B : Finset Plane,B⊆A ∧ B.card≤((rareDistances A).card+(pinnedFrequent A o).card+1)*
          (2*((rareDistances A).card+2)) ∧
        ∀x∈A,∀y∈A,x≠y→x∉insert o (A\Q)→y∉insert o (A\Q)→
          (dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B := by
  classical
  let R := (rareDistances A).card
  let K := R+2
  let M := R+(pinnedFrequent A o).card+1
  let T := insert 0 (rareDistances A ∪ pinnedFrequent A o)
  let W := insert o (A\Q)
  obtain ⟨ho,wx,wy,axis,normal⟩ := strict_coordinates Q o size exposed
  obtain ⟨b,lens,_⟩ := supporting_lens Q o ho wx wy axis normal
  let V := top K (lengths A)
  have cv : V.card=K := (card_top _ _).trans (Nat.min_eq_left enough)
  have rich : 1<(V\rareDistances A).card := by
    have lower := le_card_sdiff (rareDistances A) V
    rw [cv] at lower
    change (R+2)-R≤_ at lower
    omega
  obtain ⟨d,hd,e,he,ne⟩ := one_lt_card.mp rich
  have popular {r : ℝ} (hr : r∈V\rareDistances A) : A.card<pairMultiplicity A r := by
    by_contra! small
    have pr := (mem_top.mp (mem_sdiff.mp hr).1).1
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr
      ⟨pr,OMA.R_erdos_132_R3_H2_R1.positive_mult pr,small⟩)
  have dtop : d∈top K (lengths A) := (mem_sdiff.mp hd).1
  have etop : e∈top K (lengths A) := (mem_sdiff.mp he).1
  have tcard : T.card≤M :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
  have palette (x : Plane) (hx : x∈Q) : dist o x∈T := by
    by_cases same : o=x
    · subst x
      simp [T]
    apply mem_insert_of_mem
    by_cases freq : A.card<pairMultiplicity A (dist o x)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ (sub hx),freq⟩)
    · have pr := length_mem (sub ho) (sub hx) same
      exact mem_union_left _ (mem_filter.mpr
        ⟨pr,OMA.R_erdos_132_R3_H2_R1.positive_mult pr,le_of_not_gt freq⟩)
  let B := extremes K Q o b T ∩ Q
  have inA : B⊆A := fun _ hx=>sub (mem_inter.mp hx).2
  have bcard : B.card≤M*(2*K) :=
    ((card_le_card (inter_subset_left (s₁:=extremes K Q o b T) (s₂:=Q))).trans
      (extremes_card K T lens)).trans (Nat.mul_le_mul_right _ tcard)
  have outside {x : Plane} (hx : x∈A) (no : x∉W) : x∈Q ∧ x≠o := by
    constructor
    · by_contra hq
      exact no (mem_insert_of_mem (mem_sdiff.mpr ⟨hx,hq⟩))
    · intro eq
      subst x
      exact no (mem_insert_self o _)
  have endpoint {x y : Plane} (hx : x∈Q) (hy : y∈Q) (xo : x≠o) (yo : y≠o)
      (xy : x≠y) (rank : dist y x∈top K (lengths A)) : x∈B :=
    mem_inter.mpr ⟨endpoint_of_noncentral lens hx hy xo (palette x hx) yo
      (restrict_top sub (length_mem hy hx (Ne.symm xy)) rank),hx⟩
  have support : ∀x∈A,∀y∈A,x≠y→x∉W→y∉W→
      (dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B := by
    intro x hx y hy xy xw yw hit
    obtain ⟨xq,xo⟩ := outside hx xw
    obtain ⟨yq,yo⟩ := outside hy yw
    have rank : dist x y∈top K (lengths A) := by
      rcases hit with q|q
      · rw [q]; exact dtop
      · rw [q]; exact etop
    exact ⟨endpoint xq yq xo yo xy (by rwa [dist_comm y x]),endpoint yq xq yo xo xy.symm rank⟩
  exact ⟨d,e,dtop,etop,ne,popular hd,popular he,B,inA,bcard,support⟩

/-- A common one-pencil support after deletions, for any sharp estimate on the
number of incidences of two upper-ranked lengths to the exceptional centres. -/
theorem shallow_of_centre_excess (A Q : Finset Plane) (sub : Q⊆A) (o : Plane)
    (size : 3≤Q.card) (exposed : IsExposed ℝ (Q : Set Plane) {o})
    (enough : (rareDistances A).card+2≤(lengths A).card)
    (extra : ℕ)
    (cost : ∀ d ∈ top ((rareDistances A).card+2) (lengths A),
      ∀e∈top ((rareDistances A).card+2) (lengths A), d≠e→
      (∑z∈A,((insert o (A\Q)).filter (fun w=>dist z w∈({d,e}:Finset ℝ))).card)≤A.card+extra) :
    A.card+2≤extra+4*(4*((rareDistances A).card+1)+1)*((rareDistances A).card+2)*
      ((rareDistances A).card+(pinnedFrequent A o).card+1) := by
  classical
  let R := (rareDistances A).card
  let K := R+2
  let M := R+(pinnedFrequent A o).card+1
  let C := 4*(R+1)+1
  let W := insert o (A\Q)
  obtain ⟨d,e,dtop,etop,ne,dp,ep,B,inA,bcard,support⟩ :=
    shallow_two_row_support A Q sub o size exposed enough
  have cap {r : ℝ} (hr : r∈top K (lengths A)) :
      (Erdos132.RobustPencilIncidence.edges B r).card≤2*(C*B.card) := by
    have h := row_on_subset inA hr
    have index : K-1=R+1 := by dsimp [K]; omega
    change (row B r).card≤2*(C*B.card)
    simpa only [index,C,Nat.mul_assoc] using h
  have bound := two_frequent_of_centre_excess A B W ne dp ep
    extra (C*B.card) (cost d dtop e etop ne) (cap dtop) (cap etop) support
  change A.card+2≤extra+4*C*K*M
  calc
    _≤extra+2*(C*B.card) := bound
    _≤extra+2*(C*(M*(2*K))) := Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C bcard)) _
    _=_ := by ring

/-- The unconditional two-circle incidence bound yields the explicit quadratic
deletion error without assuming a bound on any individual distance multiplicity. -/
theorem shallow_exposed (A Q : Finset Plane) (sub : Q⊆A) (o : Plane)
    (size : 3≤Q.card) (exposed : IsExposed ℝ (Q : Set Plane) {o})
    (enough : (rareDistances A).card+2≤(lengths A).card) :
    A.card+2≤4*((A\Q).card*((A\Q).card+1))+
      4*(4*((rareDistances A).card+1)+1)*((rareDistances A).card+2)*
      ((rareDistances A).card+(pinnedFrequent A o).card+1) := by
  classical
  apply shallow_of_centre_excess A Q sub o size exposed enough
  intro d _ e _ _
  let W := insert o (A\Q)
  have h := two_radii A W d e
  have c : W.card≤(A\Q).card+1 := card_insert_le _ _
  have c' : W.card-1≤(A\Q).card := by omega
  have prod := Nat.mul_le_mul c c'
  rw [Nat.mul_comm ((A\Q).card+1) ((A\Q).card)] at prod
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 prod) _)

/-- The complete dichotomy includes all finite retained sets, including a
retained singleton, and uses the same vertex test as convex peeling. -/
theorem shallow_vertex_dichotomy (A Q : Finset Plane) (sub : Q⊆A) (o : Plane) (ho : o∈Q)
    (vertex : o∉convexHull ℝ (↑(Q.erase o) : Set Plane)) :
    A.card≤2+2*((rareDistances A).card+1)^2 ∨
    A.card+2≤4*((A\Q).card*((A\Q).card+1))+
      4*(4*((rareDistances A).card+1)+1)*((rareDistances A).card+2)*
      ((rareDistances A).card+(pinnedFrequent A o).card+1) := by
  classical
  by_cases enough : (rareDistances A).card+2≤(lengths A).card
  · by_cases size : 3≤Q.card
    · exact Or.inr (shallow_exposed A Q sub o size
        (Erdos132.RobustPencilIncidence.exposed_of_peel_vertex Q ho vertex) enough)
    · have diff := Finset.card_sdiff_of_subset sub
      by_cases none : (A\Q).card=0
      · left
        omega
      · right
        have nat : (A\Q).card+1≤(A\Q).card*((A\Q).card+1) := by
          have h := Nat.mul_le_mul_right ((A\Q).card+1) (show 1≤(A\Q).card by omega)
          simpa only [Nat.one_mul] using h
        have lang : 4*((A\Q).card+1)≤4*((A\Q).card*((A\Q).card+1)) := Nat.mul_le_mul_left 4 nat
        omega
  · left
    by_cases two : 2≤A.card
    · have h := OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A two
      change A.card-2≤2*(lengths A).card^2 at h
      have bound : (lengths A).card≤(rareDistances A).card+1 := by omega
      have squares : (lengths A).card^2≤((rareDistances A).card+1)^2 := by
        simpa only [pow_two] using Nat.mul_le_mul bound bound
      omega
    · omega

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.shallow_of_centre_excess
#print axioms PinnedPencils.Linear.shallow_exposed
#print axioms PinnedPencils.Linear.shallow_vertex_dichotomy

#print axioms PinnedPencils.Linear.shallow_two_row_support
