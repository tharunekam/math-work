import MarkerTally

namespace Rule30TriangleLog
open Rule30TriangleBand Rule30TriangleSum Rule30LeftClocks

theorem high_rows (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (v : Nat → Nat → Bool) (base : ∀t,v 0 t=false ∧ v 1 t=false) (chain : Chain v)
    (coord : ∀t j, v (j+2) t=moving x t j)
    (s J P h t : Nat) (hk : h≤J) (level : (jumps v h).card=s+8)
    (period : clock v h=P) (age : J*P≤t) :
    3*s≤win (clipped x t) 0 J := by
  classical
  let good:=(jumps v h).filter (fun j=>8≤j)
  let start:=fun j : Nat=>j-8
  let sites:=good.image start
  have memgood {j} (e : j∈good) : j∈jumps v h ∧ 8≤j := Finset.mem_filter.mp e
  have card : sites.card=good.card := by
    apply Finset.card_image_iff.mpr
    intro i hi j hj eq
    have i8:=(memgood hi).2
    have j8:=(memgood hj).2
    change i-8=j-8 at eq
    omega
  have enough:=usable_jumps v h
  change (jumps v h).card≤good.card+8 at enough
  have grow : J≤J*P := by
    have pos : 1≤P := by have e:=clock_pos v h; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left J pos
  have enough_age : h*clock v h≤t := by
    rw [period]
    exact le_trans (Nat.mul_le_mul_right P hk) age
  have bound:=three_per_marker (clipped x t) J sites (by
    intro a ha b hb ab
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
    have ai:=memgood hi
    have bj:=memgood hj
    have ii:=(mem_jumps ..).1 ai.1
    have jj:=(mem_jumps ..).1 bj.1
    change i-8<j-8 at ab
    change i-8+3≤j-8
    have gap:=gap_five base chain i j (by omega) ii.2 jj.2
    omega) (by
    intro a ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ha
    have m:=memgood hj
    have lo:=(mem_jumps ..).1 m.1
    change j-8+2<J
    omega) (by
    intro a ha i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ha
    have m:=memgood hj
    have lo:=(mem_jumps ..).1 m.1
    have off (d : Nat) (_ : d≤2) : moving x (t+d) (start j+6)=false := by
      rw [←coord,show start j+6+2=j by dsimp [start]; omega]
      exact jump_white_from v base chain h j m.1 _ (by omega)
    have white:=white_forces_three (moving x) (moving_rule x law) t (start j) off i hi
    have inside : start j+i+1≤2*t := by dsimp [start]; omega
    simp only [clipped,if_pos inside]
    omega)
  rw [card] at bound
  omega

theorem low_rows (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (v : Nat → Nat → Bool) (base : ∀t,v 0 t=false ∧ v 1 t=false) (chain : Chain v)
    (coord : ∀t j, v (j+2) t=moving x t j)
    (q P J t : Nat) (room : q*(2*P+1)+8≤J) (cap : clock v J≤P) (age : J*P≤t) :
    q≤win (clipped x t) 0 J+win (clipped x (t+clock v J)) 0 J := by
  let p:=clock v J
  let W:=2*P+1
  have pos : 1≤P := by have z:=clock_pos v J; omega
  have grow : J≤J*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left J pos
  have time : J*p≤t := le_trans (Nat.mul_le_mul_left J cap) age
  have nz : p%5≠0 := by dsimp [p]; rw [clock_exact_count]; exact dyadic_nonfive _
  have pref:=prefix_bound v base chain J
  have window (a : Nat) (lt : a<q) :
      1≤win (clipped x t) (a*W) W+win (clipped x (t+p)) (a*W) W := by
    have mul : (a+1)*W≤q*W := Nat.mul_le_mul_right W lt
    rw [Nat.succ_mul] at mul
    change q*W+8≤J at room
    have rep (i : Fin 7) : moving x (t+p) (a*W+i.val)=moving x t (a*W+i.val) := by
      rw [←coord,←coord]
      apply pref (a*W+i.val+2) _ t time
      omega
    obtain ⟨i,hi,bb⟩:=defect_band (moving x) (moving_rule x law) t (a*W) p nz rep
    have md : p≤P := cap
    have length : i<W := by dsimp [W]; omega
    rcases bb with one|two
    · have z:=win_one (clipped x t) (a*W) i W length
      have b : a*W+i+1≤2*t := by omega
      simp only [clipped,if_pos b] at z
      omega
    · have z:=win_one (clipped x (t+p)) (a*W) i W length
      have b : a*W+i+1≤2*(t+p) := by omega
      simp only [clipped,if_pos b] at z
      omega
  have add (i : Nat) (le : i≤q) :
      i≤win (clipped x t) 0 (i*W)+win (clipped x (t+p)) 0 (i*W) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have first:=ih (by omega)
      have next:=window i (by omega)
      rw [Nat.succ_mul,win_split,win_split,Nat.zero_add]
      omega
  have e:=add q (Nat.le_refl _)
  have inside : 0+q*W≤J := by change q*W+8≤J at room; omega
  have i1:=win_subset (clipped x t) 0 (q*W) J inside
  have i2:=win_subset (clipped x (t+p)) 0 (q*W) J inside
  exact le_trans e (Nat.add_le_add i1 i2)

end Rule30TriangleLog
#print axioms Rule30TriangleLog.high_rows
#print axioms Rule30TriangleLog.low_rows
