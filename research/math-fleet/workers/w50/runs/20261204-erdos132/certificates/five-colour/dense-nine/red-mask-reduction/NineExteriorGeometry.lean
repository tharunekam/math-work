import NineStarLinkGeometry
import RedMaskReconstruction

namespace Erdos132.NineExteriorGeometry

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.NineStarLink
open Erdos132.FiveColourRejection Erdos132.RedMask

private theorem comm {m k : Nat} (d : Colouring m k) (i j : Fin m) :
    label d i j=label d j i := by simp only [label,min_comm i j,max_comm i j]

private def append {m n : Nat} (v : Fin m ↪ Fin n) (x : Fin n) (fresh : ∀i,v i≠x) :
    Fin (m+1) ↪ Fin n where
  toFun := Fin.lastCases x v
  inj' := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _; rfl
    · intro eq
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
      exact (fresh b eq.symm).elim
    · intro eq
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at eq
      exact (fresh a eq).elim
    · intro eq
      simp only [Fin.lastCases_castSucc] at eq
      exact congrArg Fin.castSucc (v.injective eq)

private theorem append_old {m n : Nat} (v : Fin m ↪ Fin n) (x : Fin n) (fresh : ∀i,v i≠x) (i : Fin m) :
    append v x fresh i.castSucc=v i := by
  change Fin.lastCases x v i.castSucc=_
  exact Fin.lastCases_castSucc i

private theorem append_last {m n : Nat} (v : Fin m ↪ Fin n) (x : Fin n) (fresh : ∀i,v i≠x) :
    append v x fresh (Fin.last m)=x := by
  change Fin.lastCases x v (Fin.last m)=_
  exact Fin.lastCases_last

noncomputable def inverseHue {m n : Nat} {c : Colouring m 5} {d : Colouring n 5}
    (e : Embedding c d) : Equiv.Perm (Fin 5) :=
  (Equiv.ofBijective e.colour ⟨e.colour.injective,Finite.surjective_of_injective e.colour.injective⟩).symm

noncomputable def radial {m n : Nat} {c : Colouring m 5} {d : Colouring n 5}
    (e : Embedding c d) (x : Fin n) : Nat :=
  encode m (fun i => inverseHue e (label d (e.site i) x))

theorem radial_edge {m n : Nat} {c : Colouring m 5} {d : Colouring n 5}
    (e : Embedding c d) (x : Fin n) (i : Fin m) :
    e.colour (digit5 (radial e x) i.val)=label d (e.site i) x := by
  rw [radial,digit_encode]
  exact (inverseHue e).symm_apply_apply _

private def from_upper {m n : Nat} (c : Colouring m 5) (d : Colouring n 5)
    (v : Fin m ↪ Fin n) (f : Fin 5 ↪ Fin 5) (upper : ∀i j,i<j→label d (v i) (v j)=f (c i j)) :
    Embedding c d where
  site := v
  colour := f
  edges := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · simpa only [label,min_eq_left h.le,max_eq_right h.le] using upper i j h
    · simpa only [label,min_eq_right h.le,max_eq_left h.le] using
        (comm d (v i) (v j)).trans (upper j i h)

private def appendRow {m n : Nat} {c : Colouring m 5} {d : Colouring n 5} (next : Colouring (m+1) 5)
    (e : Embedding c d) (x : Fin n) (fresh : ∀i,e.site i≠x) (row : Fin m→Fin 5)
    (original : ∀i j,i<j → next i.castSucc j.castSucc=c i j)
    (last : ∀i,next i.castSucc (Fin.last m)=row i)
    (agree : ∀i,label d (e.site i) x=e.colour (row i)) :
    Embedding next d := by
  apply from_upper next d (append e.site x fresh) e.colour
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i <;> intro j <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · intro h; exact (lt_irrefl _ h).elim
  · intro h; exact (not_lt_of_ge (Fin.le_last _) h).elim
  · intro _
    simpa only [append_old,append_last,last] using agree a
  · intro h
    have lt : a<b := h
    have edge := e.edges a b lt.ne
    change label d _ _=e.colour _ at edge
    simpa only [append_old,original a b lt,label,min_eq_left lt.le,max_eq_right lt.le] using edge

@[expose] def one (m code w : Nat) : Star := ⟨m,code,false,w,0,0⟩
@[expose] def two (m code w z : Nat) (a : Fin 5) : Star := ⟨m,code,true,w,z,a.val⟩

private theorem one_old (m code w : Nat) (i j : Fin m) :
    table (one m code w) i.castSucc j.castSucc=board m code i j := by
  apply Fin.ext
  simp [table,one,labelAt,board,j.isLt]

private theorem one_spoke (m code w : Nat) (i : Fin m) :
    table (one m code w) i.castSucc (Fin.last m)=digit5 w i.val := by
  apply Fin.ext
  simp [table,one,labelAt,digit5,i.isLt]

noncomputable def oneEmbedding {m n code : Nat} {d : Colouring n 5}
    (e : Embedding (board m code) d) (x : Fin n) (fresh : ∀i,e.site i≠x) :
    Embedding (table (one m code (radial e x))) d :=
  appendRow _ e x fresh (fun i => digit5 (radial e x) i.val)
    (fun i j _ => one_old _ _ _ i j) (one_spoke _ _ _) (fun i => (radial_edge e x i).symm)

private theorem two_old (m code w z : Nat) (c : Fin 5) (i j : Fin (m+1)) (lt : i<j) :
    table (two m code w z c) i.castSucc j.castSucc=table (one m code w) i j := by
  apply Fin.ext
  have bound : j.val≤m := by omega
  by_cases hj : j.val<m
  · simp [table,two,one,labelAt,hj]
  · have equal : j.val=m := by omega
    have smaller : i.val<m := by change i.val<j.val at lt; omega
    simp [table,two,one,labelAt,equal,smaller]

private theorem two_spoke (m code w z : Nat) (c : Fin 5) (i : Fin (m+1)) :
    table (two m code w z c) i.castSucc (Fin.last (m+1)) =
      Fin.lastCases c (fun a : Fin m => digit5 z a.val) i := by
  refine Fin.lastCases ?_ (fun k => ?_) i <;> apply Fin.ext
  · simp [table,two,labelAt,Nat.mod_eq_of_lt c.isLt]
  · simp [table,two,labelAt,digit5,k.isLt]

/-- Both exterior vectors and the edge between them describe an actual
injectively numbered five-colour diagram. -/
noncomputable def twoEmbedding {m n code : Nat} {d : Colouring n 5}
    (e : Embedding (board m code) d) (x y : Fin n) (xf : ∀i,e.site i≠x)
    (yf : ∀i,e.site i≠y) (xy : x≠y) :
    Embedding (table (two m code (radial e x) (radial e y) (inverseHue e (label d x y)))) d := by
  let first := oneEmbedding e x xf
  let a := inverseHue e (label d x y)
  have fresh : ∀i : Fin (m+1),first.site i≠y := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change append e.site x xf (Fin.last m)≠y
      simpa only [append_last] using xy
    · change append e.site x xf j.castSucc≠y
      simpa only [append_old] using yf j
  let row : Fin (m+1)→Fin 5 := Fin.lastCases a (fun i : Fin m => digit5 (radial e y) i.val)
  have agree (i : Fin (m+1)) : label d (first.site i) y=first.colour (row i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change label d (append e.site x xf (Fin.last m)) y=e.colour (row (Fin.last m))
      simp only [append_last,row,Fin.lastCases_last]
      exact ((inverseHue e).symm_apply_apply _).symm
    · change label d (append e.site x xf j.castSucc) y=e.colour (row j.castSucc)
      simpa only [append_old,row,Fin.lastCases_castSucc] using (radial_edge e y j).symm
  exact appendRow _ first y fresh row (two_old _ _ _ _ a) (two_spoke _ _ _ _ a) agree

theorem two_realizable {m n code : Nat} {d : Colouring n 5} (actual : Realizable d)
    (e : Embedding (board m code) d) (x y : Fin n) (xf : ∀i,e.site i≠x)
    (yf : ∀i,e.site i≠y) (xy : x≠y) :
    Realizable (table (two m code (radial e x) (radial e y) (inverseHue e (label d x y)))) :=
  restrict_realization (twoEmbedding e x y xf yf xy) actual

theorem exterior_sites {m n k : Nat} (v : Fin m ↪ Fin n) (balance : m+k=n) :
    ∃ rem : Fin k ↪ Fin n,
      (∀i u,v i≠rem u) ∧ (∀x : Fin n,(∃i,v i=x) ∨ ∃u,rem u=x) := by
  classical
  let old := (Finset.univ : Finset (Fin m)).image v
  let left := (Finset.univ : Finset (Fin n)) \ old
  have oc : old.card=m := by simp [old,Finset.card_image_of_injective _ v.injective]
  have lc : left.card=k := by
    change (Finset.univ \ old).card=k
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,oc]
    omega
  let q : Fin k ≃ left := (Finset.equivFinOfCardEq lc).symm
  let rem : Fin k ↪ Fin n := ⟨fun u => (q u).val,Subtype.val_injective.comp q.injective⟩
  refine ⟨rem,?_,?_⟩
  · intro i u eq
    have present : rem u∈old := eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    exact (Finset.mem_sdiff.mp (q u).property).2 present
  · intro x
    by_cases used : x∈old
    · obtain ⟨i,_,e⟩ := Finset.mem_image.mp used
      exact Or.inl ⟨i,e⟩
    · let u : left := ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,used⟩⟩
      exact Or.inr ⟨q.symm u,congrArg Subtype.val (q.apply_symm_apply u)⟩

abbrev pairCount {n k : Nat} (c : Colouring n k) (r : Fin k) :=
  Fintype.card {q : Fin n×Fin n // q.1≠q.2 ∧ label c q.1 q.2=r}/2

theorem full_embedding_counts {n k : Nat} {src dst : Colouring n k}
    (e : Embedding src dst) (c : Fin k) : pairCount src c=pairCount dst (e.colour c) :=
  multiplicity_eq_of_relabelling
    (Equiv.ofBijective e.site ⟨e.site.injective,Finite.surjective_of_injective e.site.injective⟩)
    (Equiv.ofBijective e.colour ⟨e.colour.injective,Finite.surjective_of_injective e.colour.injective⟩)
    e.edges c

theorem seven_full_counts {code : Nat} {d : Colouring 9 5} (e : Embedding (board 7 code) d)
    (x y : Fin 9) (xf : ∀i,e.site i≠x) (yf : ∀i,e.site i≠y) (xy : x≠y) (a : Fin 5) :
    pairCount (table (two 7 code (radial e x) (radial e y) (inverseHue e (label d x y)))) a =
      pairCount d (e.colour a) :=
  full_embedding_counts (twoEmbedding e x y xf yf xy) a

end Erdos132.NineExteriorGeometry
#print axioms Erdos132.NineExteriorGeometry.radial_edge
#print axioms Erdos132.NineExteriorGeometry.oneEmbedding
#print axioms Erdos132.NineExteriorGeometry.two_realizable
#print axioms Erdos132.NineExteriorGeometry.exterior_sites
#print axioms Erdos132.NineExteriorGeometry.seven_full_counts
