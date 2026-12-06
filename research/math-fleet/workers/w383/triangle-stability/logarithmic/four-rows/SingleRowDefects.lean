import LogTriangle

namespace Rule30TriangleLog
open Rule30TriangleBand Rule30TriangleSum Rule30LeftClocks

private theorem shift_separates (b p : Nat) (nz : p%5≠0) :
    ∃i : Fin 5, ether (b+i.val+p)≠ether (b+i.val) := by
  have finite : ∀a d : Fin 5, d.val≠0 → ∃i : Fin 5,
      ether (a.val+i.val+d.val)≠ether (a.val+i.val) := by decide
  obtain ⟨i,h⟩:=finite ⟨b%5,Nat.mod_lt _ (by decide)⟩
    ⟨p%5,Nat.mod_lt _ (by decide)⟩ nz
  refine ⟨i,?_⟩
  change ether (b%5+i.val+p%5)≠ether (b%5+i.val) at h
  unfold ether at h ⊢
  simpa only [show (b%5+i.val+p%5)%5=(b+i.val+p)%5 by omega,
    show (b%5+i.val)%5=(b+i.val)%5 by omega] using h

theorem single_row_band (u : Nat → Nat → Bool)
    (law : ∀ t j, u (t+1) (j+2)=FourStrip.rule (u t j) (u t (j+1)) (u t (j+2)))
    (t R p : Nat) (nz : p%5≠0)
    (endRepeat : ∀i : Fin 5, u (t+p) (R+2*p+i.val)=u t (R+2*p+i.val)) :
    ∃j,j≤2*p ∧ defect (u t) (R+j)≠0 := by
  classical
  apply Classical.byContradiction
  intro missing
  have clean (i : Nat) (h : i≤2*p) : defect (u t) (R+i)=0 := by
    apply Classical.byContradiction
    intro no
    exact missing ⟨i,h,no⟩
  obtain ⟨q,_,origin⟩:=band_phase (u t) R (2*p) clean
  obtain ⟨i,diff⟩:=shift_separates (q+2*p) p nz
  have first:=origin (2*p+i.val) (by omega)
  have next:=moving_patch u law t R (2*p+6) q origin p i.val (by omega)
  rw [show R+i.val+2*p=R+2*p+i.val by omega,endRepeat i,
    show R+2*p+i.val=R+(2*p+i.val) by omega,first] at next
  apply diff
  rw [show q+2*p+i.val+p=q+i.val+3*p by omega,
    show q+2*p+i.val=q+(2*p+i.val) by omega]
  exact next.symm

theorem low_single (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (v : Nat → Nat → Bool) (base : ∀t,v 0 t=false ∧ v 1 t=false) (chain : Chain v)
    (coord : ∀t j, v (j+2) t=moving x t j)
    (q P J t : Nat) (room : q*(2*P+1)+8≤J) (cap : clock v J≤P) (age : J*P≤t) :
    q≤win (clipped x t) 0 J := by
  let p:=clock v J
  let W:=2*P+1
  have pos : 1≤P := by have z:=clock_pos v J; omega
  have grow : J≤J*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left J pos
  have md : p≤P := cap
  have time : J*p≤t := le_trans (Nat.mul_le_mul_left J cap) age
  have nz : p%5≠0 := by dsimp [p]; rw [clock_exact_count]; exact dyadic_nonfive _
  have pref:=prefix_bound v base chain J
  have window (a : Nat) (lt : a<q) : 1≤win (clipped x t) (a*W) W := by
    have mul : (a+1)*W≤q*W := Nat.mul_le_mul_right W lt
    rw [Nat.succ_mul] at mul
    change q*W+8≤J at room
    have size : W=2*P+1 := rfl
    have rep (i : Fin 5) : moving x (t+p) (a*W+2*p+i.val)=moving x t (a*W+2*p+i.val) := by
      rw [←coord,←coord]
      exact pref (a*W+2*p+i.val+2) (by omega) t time
    obtain ⟨i,hi,bb⟩:=single_row_band (moving x) (moving_rule x law) t (a*W) p nz rep
    have length : i<W := by omega
    have z:=win_one (clipped x t) (a*W) i W length
    have b : a*W+i+1≤2*t := by omega
    simp only [clipped,if_pos b] at z
    omega
  have add (i : Nat) (le : i≤q) : i≤win (clipped x t) 0 (i*W) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have first:=ih (by omega)
      have next:=window i (by omega)
      rw [Nat.succ_mul,win_split,Nat.zero_add]
      omega
  have inside : 0+q*W≤J := by change q*W+8≤J at room; omega
  exact le_trans (add q (Nat.le_refl _)) (win_subset (clipped x t) 0 (q*W) J inside)

def rowThreshold (s : Nat) := (3*s*(2*periodLimit s+1)+8)*periodLimit s

theorem row_defect_log (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (s t : Nat) (old : rowThreshold s≤t) :
    3*s≤badRow x t := by
  classical
  let v:=fun (j t : Nat)=>x t ((j:Int)-2-(t:Int))
  have base (t : Nat) : v 0 t=false ∧ v 1 t=false := by
    constructor <;> apply Rule30SevenWedge.white_left x law left <;> omega
  have chain : Chain v := by
    intro j t
    dsimp [v]
    rw [law,show ((j+2:Nat):Int)-2-((t+1:Nat):Int)-1=(j:Int)-2-(t:Int) by omega,
      show ((j+2:Nat):Int)-2-((t+1:Nat):Int)=((j+1:Nat):Int)-2-(t:Int) by omega,
      show ((j+1:Nat):Int)-2-(t:Int)+1=((j+2:Nat):Int)-2-(t:Int) by omega]
  have coord (t j : Nat) : v (j+2) t=moving x t j := by
    unfold moving
    dsimp [v]
    rw [show ((j+2:Nat):Int)-2=(j:Int) by omega]
  let P:=periodLimit s
  let J:=3*s*(2*P+1)+8
  change J*P≤t at old
  apply le_trans _ (clipped_le x t J)
  by_cases high : s+8≤(jumps v J).card
  · obtain ⟨h,le,level⟩:=first_count v J (s+8) high
    have period : clock v h=P := by simp [clock_exact_count,level,P,periodLimit]
    exact high_rows x law v base chain coord s J P h t le level period old
  · have cap : clock v J≤P := by
      rw [clock_exact_count]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact low_single x law v base chain coord (3*s) P J t (Nat.le_refl _) cap old

end Rule30TriangleLog
#print axioms Rule30TriangleLog.single_row_band
#print axioms Rule30TriangleLog.low_single
#print axioms Rule30TriangleLog.row_defect_log
