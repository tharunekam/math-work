import ComposeOrdinaryAPPartitions
import SelectOriginalProductPartition

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- One genuine positive marked subrectangle of a prescribed common
ordinary stride. Its two actual index maps record inclusion in the
original intervals; both short terminal tails are covered. -/
structure OriginalMarkedRectangleRefinement {W H : ℕ} (step K : ℕ)
    (S : Finset (Fin W × Fin H)) (δ : ℝ) where
  w : ℕ
  h : ℕ
  wlo : K≤w
  whi : w<2*K
  hlo : K≤h
  hhi : h<2*K
  x₀ : ℕ
  y₀ : ℕ
  xstart : x₀<W
  ystart : y₀<H
  x : Fin w → Fin W
  y : Fin h → Fin H
  xval : ∀ j, (x j).val=x₀+j.val*step
  yval : ∀ j, (y j).val=y₀+j.val*step
  marks : Finset (Fin w × Fin h)
  origin : ∀ z, z ∈ marks ↔ (x z.1,y z.2) ∈ S
  mass : δ*((w*h:ℕ):ℝ) ≤ marks.card

theorem select_genuine_marked_rectangle_step {W H step K : ℕ} (sp : 0<step) (kp : 0<K)
    (wroom : step*K≤W) (hroom : step*K≤H) (S : Finset (Fin W × Fin H))
    {δ : ℝ} (dp : 0<δ) (mass : δ*((W*H:ℕ):ℝ)≤S.card) :
    Nonempty (OriginalMarkedRectangleRefinement step K S δ) := by
  classical
  obtain ⟨P,px⟩ := exists_ordinary_ap_partition sp kp wroom
  obtain ⟨Q,qy⟩ := exists_ordinary_ap_partition sp kp hroom
  let _ : Nonempty P.Label := ⟨(P.index.symm ⟨0,(Nat.mul_pos sp kp).trans_le wroom⟩).1⟩
  let _ : Nonempty Q.Label := ⟨(Q.index.symm ⟨0,(Nat.mul_pos sp kp).trans_le hroom⟩).1⟩
  obtain ⟨a,b,_,weight⟩ := select_original_product_partition P.length Q.length
    (fun i => kp.trans_le (px i).2.1) (fun j => kp.trans_le (qy j).2.1)
    (fun i j => P.index ⟨i,j⟩) (fun i j => Q.index ⟨i,j⟩) P.index.bijective Q.index.bijective S dp
    (by simpa only [Fintype.card_fin] using mass)
  have vx (j : Fin (P.length a)) : (P.index ⟨a,j⟩).val=P.start a+j.val*step := by
    simpa only [(px a).1] using P.value a j
  have vy (j : Fin (Q.length b)) : (Q.index ⟨b,j⟩).val=Q.start b+j.val*step := by
    simpa only [(qy b).1] using Q.value b j
  let j₀ : Fin (P.length a) := ⟨0,kp.trans_le (px a).2.1⟩
  let k₀ : Fin (Q.length b) := ⟨0,kp.trans_le (qy b).2.1⟩
  have xx : P.start a<W := by
    have h := (P.index ⟨a,j₀⟩).isLt
    simpa only [vx,j₀,Nat.zero_mul,Nat.add_zero] using h
  have yy : Q.start b<H := by
    have h := (Q.index ⟨b,k₀⟩).isLt
    simpa only [vy,k₀,Nat.zero_mul,Nat.add_zero] using h
  exact ⟨{
    w:=P.length a,h:=Q.length b,wlo:=(px a).2.1,whi:=(px a).2.2,hlo:=(qy b).2.1,hhi:=(qy b).2.2
    x₀:=P.start a,y₀:=Q.start b,xstart:=xx,ystart:=yy,x:=fun j => P.index ⟨a,j⟩,y:=fun j => Q.index ⟨b,j⟩
    xval:=vx,yval:=vy,marks:=univ.filter (fun z => (P.index ⟨a,z.1⟩,Q.index ⟨b,z.2⟩) ∈ S)
    origin:=fun z => by simp only [mem_filter,mem_univ,true_and],mass:=weight}⟩

end E138Regularity.PhysicalProbeSampling
