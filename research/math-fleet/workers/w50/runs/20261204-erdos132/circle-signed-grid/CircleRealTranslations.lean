import CircleOrderedChains

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

noncomputable def rank (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (fun a => a<x)).card

private theorem rank_lt (A : Finset ℝ) {x y : ℝ} (hx : x∈A) (xy : x<y) :
    rank A x<rank A y := by
  classical
  have sub : insert x (A.filter (fun a => a<x)) ⊆ A.filter (fun a => a<y) := by
    intro z hz
    rcases mem_insert.mp hz with eq|old
    · subst z
      exact mem_filter.mpr ⟨hx,xy⟩
    · obtain ⟨hit,lt⟩ := mem_filter.mp old
      exact mem_filter.mpr ⟨hit,lt.trans xy⟩
  have absent : x∉A.filter (fun a => a<x) := by simp
  have h := card_le_card sub
  rw [card_insert_of_notMem absent] at h
  exact h

private theorem rank_bound (A : Finset ℝ) {x : ℝ} (hx : x∈A) : rank A x<A.card := by
  classical
  have sub : insert x (A.filter (fun a => a<x)) ⊆ A := by
    intro z hz
    rcases mem_insert.mp hz with same|old
    · exact same.symm ▸ hx
    · exact (mem_filter.mp old).1
  have absent : x∉A.filter (fun a => a<x) := by simp
  have h := card_le_card sub
  rw [card_insert_of_notMem absent] at h
  exact h

private theorem rank_inj (A : Finset ℝ) {x y : ℝ} (hx : x∈A) (hy : y∈A)
    (eq : rank A x=rank A y) : x=y := by
  rcases lt_trichotomy x y with lt|same|gt
  · exact (ne_of_lt (rank_lt A hx lt) eq).elim
  · exact same
  · exact (ne_of_lt (rank_lt A hy gt) eq.symm).elim

noncomputable def gap (x y : ℕ→ℝ) (i : ℕ) := (x (i+1)-x i,y (i+1)-y i)

/-- The ordinary translated-chain estimate with genuinely independent real
translation sets in the two coordinates. A repeated gap is counted with its
index. All grid points and their rank changes are derived in the proof. -/
theorem real_translates (U V X Y : Finset ℝ) (g M : ℕ) (x y : ℕ→ℝ)
    (widthX : X.card≤M) (widthY : Y.card≤M)
    (xs : ∀i<g,x i<x (i+1)) (ys : ∀i<g,y i<y (i+1))
    (coverX : ∀i≤g,∀a∈U,x i+a∈X) (coverY : ∀i≤g,∀b∈V,y i+b∈Y)
    (two : ∀w : ℝ×ℝ,((range g).filter (fun i => gap x y i=w)).card≤2) :
    g^3*(U.card*V.card)≤100*M^4 := by
  classical
  let T := U×ˢV
  let P (t : ℝ×ℝ) (i : ℕ) := (rank X (x i+t.1),rank Y (y i+t.2))
  let E := T×ˢrange g
  have within (t : ℝ×ℝ) (ht : t∈T) (i : ℕ) (hi : i≤g) :
      x i+t.1∈X ∧ y i+t.2∈Y :=
    ⟨coverX i hi _ (mem_product.mp ht).1,coverY i hi _ (mem_product.mp ht).2⟩
  have strict (t : ℝ×ℝ) (ht : t∈T) (i : ℕ) (hi : i<g) :
      (P t i).1<(P t (i+1)).1 ∧ (P t i).2<(P t (i+1)).2 :=
    ⟨rank_lt X (within t ht i hi.le).1 (add_lt_add_right (xs i hi) _),
     rank_lt Y (within t ht i hi.le).2 (add_lt_add_right (ys i hi) _)⟩
  have endpoints {e f : (ℝ×ℝ)×ℕ} (he : e∈E) (hf : f∈E) (eq : codeAt P e=codeAt P f) :
      x e.2+e.1.1=x f.2+f.1.1 ∧ y e.2+e.1.2=y f.2+f.1.2 ∧
      x (e.2+1)+e.1.1=x (f.2+1)+f.1.1 ∧ y (e.2+1)+e.1.2=y (f.2+1)+f.1.2 := by
    obtain ⟨et,ei⟩ := mem_product.mp he
    obtain ⟨ft,fi⟩ := mem_product.mp hf
    have ie := mem_range.mp ei
    have jf := mem_range.mp fi
    have startX : (P e.1 e.2).1=(P f.1 f.2).1 := congrArg (fun z : EdgeCode => z.1.1) eq
    have startY : (P e.1 e.2).2=(P f.1 f.2).2 := congrArg (fun z : EdgeCode => z.1.2) eq
    have jumpX : (P e.1 (e.2+1)).1-(P e.1 e.2).1=(P f.1 (f.2+1)).1-(P f.1 f.2).1 :=
      congrArg (fun z : EdgeCode => z.2.1) eq
    have jumpY : (P e.1 (e.2+1)).2-(P e.1 e.2).2=(P f.1 (f.2+1)).2-(P f.1 f.2).2 :=
      congrArg (fun z : EdgeCode => z.2.2) eq
    obtain ⟨ex,ey⟩ := strict e.1 et e.2 ie
    obtain ⟨fx,fy⟩ := strict f.1 ft f.2 jf
    have we := within e.1 et e.2 ie.le
    have wf := within f.1 ft f.2 jf.le
    have ae := within e.1 et (e.2+1) ie
    have af := within f.1 ft (f.2+1) jf
    have endX : (P e.1 (e.2+1)).1=(P f.1 (f.2+1)).1 := by omega
    have endY : (P e.1 (e.2+1)).2=(P f.1 (f.2+1)).2 := by omega
    exact ⟨rank_inj X we.1 wf.1 startX,rank_inj Y we.2 wf.2 startY,
      rank_inj X ae.1 af.1 endX,rank_inj Y ae.2 af.2 endY⟩
  have multiplicity (z : EdgeCode) : (E.filter (fun e => codeAt P e=z)).card≤2 := by
    let F := E.filter (fun e => codeAt P e=z)
    by_cases occupied : F.Nonempty
    · obtain ⟨v,hv⟩ := occupied
      let G := (range g).filter (fun i => gap x y i=gap x y v.2)
      have maps : Set.MapsTo (fun e : (ℝ×ℝ)×ℕ => e.2) (↑F) (↑G) := by
        intro e he
        obtain ⟨et,ec⟩ := mem_filter.mp he
        obtain ⟨vt,vc⟩ := mem_filter.mp hv
        obtain ⟨ax,ay,bx,byy⟩ := endpoints et vt (ec.trans vc.symm)
        apply mem_filter.mpr ⟨(mem_product.mp et).2,?_⟩
        apply Prod.ext <;> dsimp [gap] <;> linarith
      have inject : (↑F : Set ((ℝ×ℝ)×ℕ)).InjOn (fun e => e.2) := by
        intro e he f hf ij
        obtain ⟨et,ec⟩ := mem_filter.mp he
        obtain ⟨ft,fc⟩ := mem_filter.mp hf
        obtain ⟨ax,ay,_,_⟩ := endpoints et ft (ec.trans fc.symm)
        change e.2=f.2 at ij
        rw [ij] at ax ay
        exact Prod.ext (Prod.ext (by linarith) (by linarith)) ij
      exact (card_le_card_of_injOn _ maps inject).trans (two _)
    · change F.card≤2
      rw [not_nonempty_iff_eq_empty.mp occupied]
      simp
  have bound := ordered_chains T g M P (fun t ht i hi =>
    ⟨(rank_bound X (within t ht i hi).1).trans_le widthX,
     (rank_bound Y (within t ht i hi).2).trans_le widthY⟩) strict multiplicity
  simpa only [T,card_product] using bound

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.real_translates
