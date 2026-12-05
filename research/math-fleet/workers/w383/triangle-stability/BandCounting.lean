import ConeSums
import AnchorBand

namespace Rule30TriangleBand
open Rule30TriangleSum Rule30TriangleStability

def win (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => win f a n + f (a+n)

theorem win_split (f : Nat → Nat) (a k n : Nat) :
    win f a (k+n)=win f a k+win f (a+k) n := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    change win f a (k+n)+f (a+(k+n))=win f a k+(win f (a+k) n+f ((a+k)+n))
    rw [ih,Nat.add_assoc a k n]
    omega

theorem win_subset (f : Nat → Nat) (a n N : Nat) (inside : a+n≤N) :
    win f a n≤win f 0 N := by
  have base:=win_split f 0 a n
  have tail:=win_split f 0 (a+n) (N-(a+n))
  rw [show a+n+(N-(a+n))=N by omega] at tail
  simp only [Nat.zero_add] at base
  omega

theorem win_one (f : Nat → Nat) (a i n : Nat) (hi : i<n) :
    f (a+i)≤win f a n := by
  have eq:=win_split f a (i+1) (n-(i+1))
  rw [show i+1+(n-(i+1))=n by omega] at eq
  change win f a n=win f a i+f (a+i)+_ at eq
  omega

private theorem win_total (f : Nat → Nat) (n : Nat) : win f 0 n=totalN f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [win,totalN,Nat.zero_add,ih]

def slab (D : Nat → Nat → Nat) (R H : Nat) := totalN (fun t=>win (D t) R H)

private theorem one_band (f : Nat → Nat) (A p : Nat)
    (hit : ∀t, A≤t → 1≤f t+f (t+p)) (N : Nat) :
    N≤2*totalN f N+A+p := by
  have aux (n : Nat) : n≤win f A n+win f (A+p) n := by
    induction n with
    | zero => simp [win]
    | succ n ih =>
      have e:=hit (A+n) (by omega)
      rw [show A+n+p=A+p+n by omega] at e
      simp only [win]
      omega
  by_cases h : A+p≤N
  · let n:=N-(A+p)
    have h1:=win_subset f A n N (by dsimp [n]; omega)
    have h2:=win_subset f (A+p) n N (by dsimp [n]; omega)
    rw [win_total] at h1 h2
    have z:=aux n
    dsimp [n] at z h1 h2
    omega
  · omega

theorem slab_split (D : Nat → Nat → Nat) (R H W N : Nat) :
    slab D R (H+W) N=slab D R H N+slab D (R+H) W N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change slab D R (H+W) N + win (D N) R (H+W)=
      slab D R H N+win (D N) R H+(slab D (R+H) W N+win (D N) (R+H) W)
    rw [ih,win_split]
    omega

theorem packed (D : Nat → Nat → Nat)
    (each : ∀R,∃p H A : Nat,∀t,A≤t →
      1≤win (D t) R H+win (D (t+p)) R H) (m : Nat) :
    ∃ H C : Nat,∀N, m*N≤2*slab D 0 H N+C := by
  induction m with
  | zero => exact ⟨0,0,fun _=>by simp⟩
  | succ m ih =>
    obtain ⟨R,C,old⟩:=ih
    obtain ⟨p,H,A,hit⟩:=each R
    refine ⟨R+H,C+A+p,?_⟩
    intro N
    have a:=old N
    have b:=one_band (fun t=>win (D t) R H) A p hit N
    change N≤2*slab D R H N+A+p at b
    rw [Nat.succ_mul,slab_split,Nat.zero_add]
    omega

def clipped (x : Nat → Int → Bool) (t j : Nat) :=
  if j+1≤2*t then defect (moving x t) j else 0

private theorem physical (x : Nat → Int → Bool) (t j : Nat) :
    defect (moving x t) j=rowBad (x t) (((j+1:Nat):Int)-(t:Int)) := by
  unfold defect rowBad moving
  congr 1 <;> congr 1 <;> omega

private theorem clipped_span (x : Nat → Int → Bool) (t H : Nat) :
    win (clipped x t) 0 H=
      spanN (rowBad (x t)) (-(t:Int)+1) (min H (2*t)) := by
  induction H with
  | zero => rfl
  | succ H ih =>
    change win (clipped x t) 0 H+clipped x t (0+H)=_
    rw [ih,Nat.zero_add]
    by_cases h : H<2*t
    · rw [Nat.min_eq_left (by omega : H≤2*t),Nat.min_eq_left (by omega : H+1≤2*t)]
      simp only [spanN,clipped,if_pos (by omega : H+1≤2*t),physical]
      rw [show ((H+1:Nat):Int)-(t:Int)= -(t:Int)+1+(H:Int) by omega]
    · rw [Nat.min_eq_right (by omega : 2*t≤H),Nat.min_eq_right (by omega : 2*t≤H+1)]
      simp [clipped,show ¬H+1≤2*t by omega]

private theorem clipped_le (x : Nat → Int → Bool) (t H : Nat) :
    win (clipped x t) 0 H≤badRow x t := by
  let n:=min H (2*t)
  let f:=rowBad (x t)
  let a:= -(t:Int)
  have inc:=nat_split f a 1 n
  have tail:=nat_split f a (1+n) (2*t-n)
  have mn : n≤2*t:=Nat.min_le_right _ _
  rw [show 1+n+(2*t-n)=2*t+1 by omega] at tail
  rw [clipped_span]
  change spanN f (a+1) n≤spanN f a (2*t+1)
  omega

private theorem slab_in_cone (x : Nat → Int → Bool) (H N : Nat) :
    slab (clipped x) 0 H N≤defects x N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have z:=clipped_le x N H
    change slab (clipped x) 0 H N+win (clipped x N) 0 H≤defects x N+badRow x N
    omega

theorem many_defects (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (m : Nat) :
    ∃ C : Nat,∀N, m*N≤2*defects x N+C := by
  have each (R : Nat) : ∃ p H A : Nat,∀ t,A≤t →
      1≤win (clipped x t) R H+win (clipped x (t+p)) R H := by
    obtain ⟨p,A,d⟩:=eventual_band x law left R
    refine ⟨p,2*p+1,A+R+2*p+1,?_⟩
    intro t old
    obtain ⟨i,hi,hit⟩:=d t (by omega)
    rcases hit with first|second
    · have one:=win_one (clipped x t) R i (2*p+1) (by omega)
      simp only [clipped,if_pos (by omega : R+i+1≤2*t)] at one
      omega
    · have one:=win_one (clipped x (t+p)) R i (2*p+1) (by omega)
      simp only [clipped,if_pos (by omega : R+i+1≤2*(t+p))] at one
      omega
  obtain ⟨H,C,hn⟩:=packed (clipped x) each m
  exact ⟨C,fun N=>by have e:=hn N; have h:=slab_in_cone x H N; omega⟩

theorem white_excess (x : Nat → Int → Bool)
    (law : ∀ t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (left : ∀z : Int, z<0 → x 0 z=false) (K : Nat) :
    ∃ A : Nat,∀ N, A≤N → 2*N^2+K*N≤5*mass x N := by
  obtain ⟨C,hd⟩:=many_defects x law left (15*K+233)
  refine ⟨2*C+105,?_⟩
  intro N old
  have b:=triangle_charge x law N
  have h : ((15*(K:Int)+233)*(N:Int))≤2*(defects x N:Int)+(C:Int) := by exact_mod_cast (hd N)
  have p : (2:Int)*(C:Int)+105≤(N:Int) := by exact_mod_cast old
  have goal : (2:Int)*(N:Int)^2+(K:Int)*(N:Int)≤5*(mass x N:Int) := by nlinarith
  exact_mod_cast goal

end Rule30TriangleBand
#print axioms Rule30TriangleBand.packed
#print axioms Rule30TriangleBand.many_defects
#print axioms Rule30TriangleBand.white_excess
