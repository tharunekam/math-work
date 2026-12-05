import EisensteinTriangleFamily
import PlanarGram
import OMAStatements.S_erdos_132
import Mathlib.Data.List.OfFn

namespace Erdos132.EisensteinRowCriterion

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

noncomputable def embed (z : Site) : Plane :=
  !₂[(z.1:ℝ)-(z.2:ℝ)/2, (Real.sqrt 3/2)*(z.2:ℝ)]

def tipOfFin (i : Fin 3) : Tip :=
  if i=0 then .origin else if i=1 then .unit else .negativeOmega

abbrev Index (m : ℕ) := (Fin m → Bool) × Fin 3

def code (m : ℕ) (j : Index m) : Site := encode (List.ofFn j.1) (tipOfFin j.2)

noncomputable def sites (m : ℕ) : Finset Plane :=
  univ.image (fun i : Index m => embed (code m i))

class GeometryHypotheses : Prop where
  embed_norm (x y : Site) : (normSq x y : ℝ)=(dist (embed x) (embed y))^2
  word_model {m : ℕ} (w : List Bool) (hw : w.length=m) (t : Tip) :
    ∃ i : Index m, code m i=encode w t
export GeometryHypotheses (embed_norm word_model)
variable [verifiedGeometry : GeometryHypotheses]
include verifiedGeometry

def partner : Nat → List Bool → List Bool
  | 0, w => w.map Bool.not
  | _+1, [] => []
  | k+1, b::w => b::partner k w

def WordTop (k : Nat) (w v : List Bool) (s t : Tip) : Prop :=
  ∀ a b : List Bool, a.length=w.length → b.length=v.length → ∀ i j : Tip,
    normSq (encode a i) (encode b j)≠0 → grade (normSq (encode a i) (encode b j))=k →
    normSq (encode a i) (encode b j) ≤ normSq (encode w s) (encode v t)


private theorem realized {A : Finset Plane} {d : ℝ}
    (h : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨a,b⟩,hab,hd⟩ := mem_image.mp h
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  let F := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have ht : 1 < F.card := one_lt_card.mpr ⟨(a,b),mem_filter.mpr ⟨hab,hd⟩,
    (b,a),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hne.symm⟩,(dist_comm b a).trans hd⟩,
    fun he => hne (congrArg Prod.fst he)⟩
  change 1 ≤ F.card/2
  omega

private theorem multiplicity_row_bound (A : Finset Plane) (d : ℝ)
    (row : ∀ x ∈ A, (A.filter (fun y => dist x y=d)).card ≤ 2) :
    pairMultiplicity A d ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have keeps (e : Plane × Plane) (he : e∈E) : e.1 ∈ A :=
    (mem_offDiag.mp (mem_filter.mp he).1).1
  have bound (x : Plane) (hx : x∈A) : (E.filter (fun e => e.1=x)).card≤2 := by
    apply le_trans _ (row x hx)
    apply card_le_card_of_injOn Prod.snd
    · intro q hq
      obtain ⟨hq,eq⟩ := mem_filter.mp hq
      obtain ⟨he,hd⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_offDiag.mp he).2.1,eq ▸ hd⟩
    · intro q hq p hp eq
      exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm) eq
  have hsum : E.card ≤ 2*A.card := calc
    E.card = ∑ x ∈ A, (E.filter (fun e => e.1=x)).card := card_eq_sum_card_fiberwise (f := Prod.fst) (fun e he => keeps e he)
    _ ≤ ∑ _x ∈ A, 2 := sum_le_sum bound
    _ = 2*A.card := by simp [Nat.mul_comm]
  change E.card/2 ≤ A.card
  omega

private def N {m : ℕ} (p : Index m × Index m) : ℤ := normSq (code m p.1) (code m p.2)
private noncomputable def coord {m : ℕ} (i : Index m) : Plane := embed (code m i)
private theorem sq {m : ℕ} (i j : Index m) : (dist (coord i) (coord j))^2=(N (i,j) : ℝ) :=
  (embed_norm _ _).symm

private theorem realizes (hit : ∀ m k : ℕ, k≤m →
      ∃ (w v : List Bool) (i j : Tip), w.length=m ∧ v.length=m ∧
        normSq (encode w i) (encode v j)≠0 ∧ grade (normSq (encode w i) (encode v j))=k) (m k : ℕ) (valid : k≤m) :
    ∃ p : Index m × Index m, N p ≠ 0 ∧ grade (N p)=k := by
  obtain ⟨w,v,s,t,hw,hv,nz,g⟩ := hit m k valid
  obtain ⟨i,hi⟩ := word_model w hw s
  obtain ⟨j,hj⟩ := word_model v hv t
  exact ⟨(i,j),by simpa [N,hi,hj] using nz,by simpa [N,hi,hj] using g⟩

private theorem grade_yields_rare (order : ∀ k w v s t, List.length w=List.length v → k≤w.length →
      normSq (encode w s) (encode v t)≠0 → grade (normSq (encode w s) (encode v t))=k →
      WordTop k w v s t → v=partner k w ∧ s≠t) (hit : ∀ m k : ℕ, k≤m →
      ∃ (w v : List Bool) (i j : Tip), w.length=m ∧ v.length=m ∧
        normSq (encode w i) (encode v j)≠0 ∧ grade (normSq (encode w i) (encode v j))=k) (m k : ℕ) (valid : k≤m) :
    ∃ d ∈ rareDistances (sites m), grade ⌊d^2⌋=k := by
  classical
  let V : Finset ℤ := ((univ : Finset (Index m × Index m)).image N).filter (fun n => n≠0 ∧ grade n=k)
  obtain ⟨p,hp,hg⟩ := realizes hit m k valid
  have nonempty : V.Nonempty := ⟨N p,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hp,hg⟩⟩
  let L := V.max' nonempty
  have hL : L ∈ V := max'_mem V nonempty
  obtain ⟨image,Lne,Lgrade⟩ := mem_filter.mp hL
  obtain ⟨q,_,qL⟩ := mem_image.mp image
  let d := dist (coord q.1) (coord q.2)
  have dsq : d^2=(L : ℝ) := (sq q.1 q.2).trans (by exact_mod_cast qL)
  have diff : coord q.1 ≠ coord q.2 := by
    intro eq
    apply Lne
    have dz : d=0 := dist_eq_zero.mpr eq
    rw [dz,zero_pow (by decide : 2≠0)] at dsq
    exact_mod_cast dsq.symm
  have includeSite (i : Index m) : coord i∈sites m := mem_image_of_mem _ (mem_univ i)
  have Occ : d ∈ (sites m).offDiag.image (fun p => dist p.1 p.2) :=
    mem_image.mpr ⟨(coord q.1,coord q.2),mem_offDiag.mpr ⟨includeSite _,includeSite _,diff⟩,rfl⟩
  have candidate (i j : Index m) (eq : dist (coord i) (coord j)=d) :
      List.ofFn j.1=partner k (List.ofFn i.1) ∧ tipOfFin i.2≠tipOfFin j.2 := by
    have Nij : N (i,j)=L := by
      have h : ((N (i,j) : ℤ) : ℝ)=(L : ℝ) := (sq i j).symm.trans (by rw [eq,dsq])
      exact_mod_cast h
    apply order k _ _ _ _ (by simp) (by simpa using valid)
    · change N (i,j)≠0
      rwa [Nij]
    · change grade (N (i,j))=k
      rwa [Nij]
    · intro w v hw hv s t wn wg
      obtain ⟨a,ha⟩ := word_model (m:=m) w (by simpa using hw) s
      obtain ⟨b,hb⟩ := word_model (m:=m) v (by simpa using hv) t
      have Nm : N (a,b) = normSq (encode w s) (encode v t) := by simp [N,ha,hb]
      have member : N (a,b) ∈ V := mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ (a,b)),by rwa [Nm],by rwa [Nm]⟩
      have le := le_max' V _ member
      change _ ≤ N (i,j)
      rwa [← Nm,Nij]
  have rows (x : Plane) (hx : x ∈ sites m) : ((sites m).filter (fun y => dist x y=d)).card ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    let S := univ.filter (fun j : Index m => dist (coord i) (coord j)=d)
    have sub : (sites m).filter (fun y => dist (coord i) y=d) ⊆ S.image coord := by
      intro y hy
      obtain ⟨mem,eq⟩ := mem_filter.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have choices : S.card ≤ ((univ : Finset (Fin 3)).erase i.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro j hj
        have st := (candidate i j (mem_filter.mp hj).2).2
        exact mem_erase.mpr ⟨fun e => st (congrArg tipOfFin e.symm),mem_univ _⟩
      · intro j hj l hl eq
        have w := (candidate i j (mem_filter.mp hj).2).1
        have z := (candidate i l (mem_filter.mp hl).2).1
        exact Prod.ext (List.ofFn_inj.mp (w.trans z.symm)) eq
    have total := ((card_le_card sub).trans card_image_le).trans choices
    simpa using total
  refine ⟨d,mem_filter.mpr ⟨Occ,realized Occ,multiplicity_row_bound _ _ rows⟩,?_⟩
  rwa [dsq,Int.floor_intCast]

/-- The explicit 3·2^m Euclidean sites have at least m+1 globally rare lengths. -/
theorem many_rare (order : ∀ k w v s t, List.length w=List.length v → k≤w.length →
      normSq (encode w s) (encode v t)≠0 → grade (normSq (encode w s) (encode v t))=k →
      WordTop k w v s t → v=partner k w ∧ s≠t) (hit : ∀ m k : ℕ, k≤m →
      ∃ (w v : List Bool) (i j : Tip), w.length=m ∧ v.length=m ∧
        normSq (encode w i) (encode v j)≠0 ∧ grade (normSq (encode w i) (encode v j))=k) (m : ℕ) : m+1 ≤ (rareDistances (sites m)).card := by
  classical
  have sub : range (m+1) ⊆ (rareDistances (sites m)).image (fun d => grade ⌊d^2⌋) := by
    intro k hk
    have below : k<m+1 := mem_range.mp hk
    obtain ⟨d,hd,eq⟩ := grade_yields_rare order hit m k (by omega)
    exact mem_image.mpr ⟨d,hd,eq⟩
  simpa using (card_le_card sub).trans card_image_le

end Erdos132.EisensteinRowCriterion

#print axioms Erdos132.EisensteinRowCriterion.many_rare
