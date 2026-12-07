import ProjectiveFaceDegrees
import ProjectiveEdgeEnds

namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceLowerBound
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges ProjectiveEuler
open ProjectiveFaceDegrees ProjectiveEdgeEnds
noncomputable section
open scoped Classical Finset BigOperators

def supports (A : Finset Line) (m : Line) (F : Finset Line) : Finset Line :=
  A.filter (fun l => ∃ E ∈ primitiveEdges A m l, F ∈ E)

private theorem regular_wall_point {A C : Finset Line} {l : Line} (hc : C ∈ chambers A)
    (hw : l ∈ walls A C) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) :
    ∃ t : ℝ, t ∉ marks A l ∧ C ∈ affineAt A (linePt l t) := by
  obtain ⟨hl,hflip⟩ := Finset.mem_filter.mp hw
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hflip).2
  let p := sgnC C l * evalL l x
  let q := sgnC C l * evalL l y
  have hp : 0 < p := hx l hl
  have hq : q < 0 := by
    have h := hy l hl
    rw [sgnC_flipC_self, neg_mul] at h
    exact neg_pos.mp h
  let r := p / (p-q)
  have den : 0 < p-q := by linarith
  have hr : 0 < r := div_pos hp den
  have h1r : r < 1 := (div_lt_one den).mpr (by linarith)
  let z : ℝ × ℝ := ((1-r)*x.1+r*y.1, (1-r)*x.2+r*y.2)
  have mix (k : Line) : sgnC C k * evalL k z =
      (1-r)*(sgnC C k * evalL k x)+r*(sgnC C k * evalL k y) := by
    rw [evalL_combo]; ring
  have zero : sgnC C l * evalL l z = 0 := by
    rw [mix]
    change (1-r)*p+r*q=0
    dsimp only [r]
    field_simp [den.ne']; ring
  have nz : sgnC C l ≠ 0 := by by_cases h : l ∈ C <;> simp [sgnC,h]
  have onLine := (mul_eq_zero.mp zero).resolve_left nz
  obtain ⟨t,tz⟩ := exists_linePt_of_evalL_zero hn onLine
  have good (k : Line) (hk : k ∈ A.erase l) : 0 < sgnC C k * evalL k z := by
    have h1 := hx k (Finset.mem_of_mem_erase hk)
    have h2 := hy k (Finset.mem_of_mem_erase hk)
    rw [sgnC_flipC_eq (Finset.ne_of_mem_erase hk)] at h2
    rw [mix]
    exact add_pos (mul_pos (sub_pos.mpr h1r) h1) (mul_pos hr h2)
  refine ⟨t, ?_, Finset.mem_filter.mpr ⟨hc,(closure_iff_weak hc).mpr ?_⟩⟩
  · intro hmem
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hmem
    have h := good k hk
    rw [← tz, evalL_linePt_eq_mul_sub (ht k hk), he] at h
    simp at h
  · intro k hk
    rw [tz]
    by_cases he : k = l
    · subst k; rw [zero]
    · exact (good k (Finset.mem_erase.mpr ⟨he,hk⟩)).le

theorem affine_wall_support {A C : Finset Line} {m l : Line} (hm : m ∈ A)
    (hc : C ∈ chambers A) (hw : l ∈ walls A C) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) (hs : (marks A l).Nonempty) :
    l ∈ supports A m (selected A m C) := by
  have hl := (Finset.mem_filter.mp hw).1
  obtain ⟨t,htreg,hnear⟩ := regular_wall_point hc hw hn ht
  refine Finset.mem_filter.mpr ⟨hl, edgePair A m l t, (mem_primitiveEdges_iff hm hl hn ht hs _).mpr
    ⟨t,htreg,rfl⟩, ?_⟩
  rw [← incident_faces_at_regular hm hl hn ht htreg, projectiveAt_eq_image hm]
  exact Finset.mem_image.mpr ⟨C,hnear,rfl⟩

private theorem vertex_data {A : Finset Line} {l : Line} (hl : l ∈ A)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {v : ℝ × ℝ} (hv : v ∈ lineVerts A l) :
    evalL l v = 0 ∧ 2 ≤ mult A v := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
  have hL := evalL_interL_left (ht k hk)
  have hK := evalL_interL_right (ht k hk)
  refine ⟨hL, ?_⟩
  have sub : ({l,k} : Finset Line) ⊆ A.filter (fun h => evalL h (interL l k)=0) := by
    intro h hh
    rcases Finset.mem_insert.mp hh with eq | eq
    · subst h; exact Finset.mem_filter.mpr ⟨hl,hL⟩
    · have e := Finset.mem_singleton.mp eq; subst h
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk,hK⟩
  have card := Finset.card_le_card sub
  rwa [Finset.card_pair (Finset.ne_of_mem_erase hk).symm] at card

theorem three_le_face_degree {A F : Finset Line} {m : Line} (hm : m ∈ A)
    (hf : F ∈ ProjectiveFaceCount.representatives A m)
    (hs : ∀ l ∈ A, 2 ≤ (marks A l).card)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) : 3 ≤ faceDegree A m F := by
  have ht (l : Line) (hl : l ∈ A) (k : Line) (hk : k ∈ A.erase l) :=
    hnp l hl k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
  have nonempty (l : Line) (hl : l ∈ A) : (marks A l).Nonempty := by
    apply Finset.card_pos.mp
    have h := hs l hl
    omega
  have er (l : Line) (hl : l ∈ A) : (A.erase l).Nonempty := by
    obtain ⟨u,hu⟩ := nonempty l hl
    obtain ⟨k,hk,_⟩ := Finset.mem_image.mp hu
    exact ⟨k,hk⟩
  have fc : F ∈ chambers A := (Finset.mem_sdiff.mp hf).1
  have someWall : (walls A F).Nonempty := by
    by_contra none
    have reg := inReg_of_walls A F hnz hnp fc (linePt m 0)
      (fun k hk => (none ⟨k,hk⟩).elim)
    have h := reg m hm
    rw [evalL_linePt_self (hnz m hm) 0, mul_zero] at h
    exact (lt_irrefl 0 h)
  obtain ⟨l,hw⟩ := someWall
  have hl := (Finset.mem_filter.mp hw).1
  have base := affine_wall_support hm fc hw (hnz l hl) (ht l hl) (nonempty l hl)
  rw [selected_of_rep hf] at base
  obtain ⟨E,hE,hFE⟩ := (Finset.mem_filter.mp base).2
  obtain ⟨v,hv,w,hw',ne,cv,cw⟩ := two_distinct_vertex_endpoints hm hl (hnz l hl)
    (ht l hl) (hs l hl) hE
  have second (y : ℝ × ℝ) (hy : y ∈ lineVerts A l) (fy : F ∈ projectiveAt A m y) :
      ∃ k ∈ supports A m F, k ≠ l ∧ evalL k y = 0 := by
    rw [projectiveAt_eq_image hm] at fy
    obtain ⟨C,hC,sel⟩ := Finset.mem_image.mp fy
    obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hC
    have pair := two_incident_walls hc hx (vertex_data hl (ht l hl) hy).2 hnz hnp
    have two : 1 < ((walls A C).filter (fun h => evalL h y=0)).card := by omega
    obtain ⟨s,hs',t,ht',st⟩ := Finset.one_lt_card.mp two
    have lift {k : Line} (hcard : k ∈ (walls A C).filter (fun j => evalL j y=0))
        (kn : k ≠ l) : ∃ k ∈ supports A m F, k ≠ l ∧ evalL k y = 0 := by
      obtain ⟨kw,z⟩ := Finset.mem_filter.mp hcard
      have ka := (Finset.mem_filter.mp kw).1
      have supp := affine_wall_support hm hc kw (hnz k ka) (ht k ka) (nonempty k ka)
      rw [sel] at supp
      exact ⟨k,supp,kn,z⟩
    by_cases same : s = l
    · exact lift ht' (fun e => st (same.trans e.symm))
    · exact lift hs' same
  obtain ⟨s,hS,sn,sv⟩ := second v hv (cv hFE)
  obtain ⟨t,hT,tn,tw⟩ := second w hw' (cw hFE)
  have distinct : s ≠ t := by
    rintro rfl
    have cross := hnp l hl s (Finset.mem_filter.mp hS).1 sn.symm
    have h1 := eq_interL_of_evalL_zero cross (vertex_data hl (ht l hl) hv).1 sv
    have h2 := eq_interL_of_evalL_zero cross (vertex_data hl (ht l hl) hw').1 tw
    exact ne (h1.trans h2.symm)
  have sub : ({l,s,t} : Finset Line) ⊆ supports A m F := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact base
    · exact hS
    · exact hT
  have hcard := Finset.card_le_card sub
  have three : ({l,s,t} : Finset Line).card = 3 := by
    have miss : l ∉ ({s,t} : Finset Line) := by simp [sn.symm,tn.symm]
    rw [Finset.card_insert_of_notMem miss, Finset.card_pair distinct]
  rw [three] at hcard
  rw [degree_eq_supporting_lines hm er hnz hnp F]
  exact hcard

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceLowerBound
