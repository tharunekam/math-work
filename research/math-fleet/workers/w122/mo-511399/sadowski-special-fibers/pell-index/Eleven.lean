import Trace
import Gaps

namespace NegativePell
open NegativePell

private theorem sign_cases (a : Int) (n : Nat) :
    norm (a^2+1) (P a n)=1 ∨ norm (a^2+1) (P a n)= -1 := by
  by_cases h : n%2=0
  · left; rw [show n=2*(n/2) by omega]; exact norm_even a _
  · right; rw [show n=2*(n/2)+1 by omega]; exact norm_odd a _

private theorem sign_odd_trace (a : Int) (n : Nat) (h : norm (a^2+1) (P a n)=1) :
    ∃ k:Int,T a n=2*k+1 := by
  by_cases b : n%2=0
  · have eq : n=2*(n/2) := by omega
    have z:=double_trace a (n/2)
    rcases sign_cases a (n/2) with s|s
    · exact ⟨(T a (n/2))^2-1, by rw [←eq] at z; omega⟩
    · exact ⟨(T a (n/2))^2, by rw [←eq] at z; omega⟩
  · have z:=norm_odd a (n/2); rw [show 2*(n/2)+1=n by omega] at z; omega

private theorem double_le (a:Int) (ha:1≤a) {i j:Nat} (hi:0<i) (h:i<j) :
    2*T a i≤T a j := by
  have g:=growth a ha i hi;have m:=mono a ha (i:=i+1) (j:=j) (by omega);omega

private theorem square_le (a:Int) (ha:1≤a) {i j:Nat} (h:2*i≤j) : (T a i)^2≤T a j := by
  have z:=double_trace a i;have m:=mono a ha h;have s:=sign_cases a i;have p:=(pos a ha j).1
  rcases s with s|s <;> omega

private theorem sizes (a:Int) (ha:1≤a) (i:Nat) (s:norm (a^2+1) (P a i)= -1) :
    3≤T a (2*i) ∧ 17≤T a (4*i) ∧ 5*T a (2*i)≤T a (4*i) := by
  have b:=double_trace a i;rw [s] at b
  have p:=(pos a ha i).1
  have q:=Int.mul_nonneg (by omega : 0≤T a i-1) (by omega : 0≤T a i+1)
  have x : 3≤T a (2*i) := by grind
  have z:=double_trace a (2*i);rw [norm_even] at z
  rw [show 2*(2*i)=4*i by omega] at z
  have r:=Int.mul_nonneg (by omega : 0≤T a (2*i)-3) (by omega : 0≤2*T a (2*i)+6)
  have k:=Int.mul_nonneg (by omega : 0≤T a (2*i)-3) (by omega : 0≤2*T a (2*i)+1)
  grind

private theorem middle_id (a:Int) (i n:Nat) (s:norm (a^2+1) (P a i)= -1) :
    2*((T a (i+n))^2-(1+T a i*T a (i+n+n)))=
      T a (2*n)-(2+norm (a^2+1) (P a n)) := by
  have h:=middle_difference a i n s;have g:=double_trace a n;omega

private theorem correction_id (a:Int) (i l:Nat)
    (s:norm (a^2+1) (P a i)= -1) :
    4*(1+T a i*T a (i+(i+l)+(i+l)))-(2*T a (i+(i+l))-T a l)^2=
    2*norm (a^2+1) (P a l)*T a (2*i)-(T a l)^2+4-2*norm (a^2+1) (P a l) := by
  have k:=middle_id a i (i+l) s
  have sn : norm (a^2+1) (P a (i+l))= -norm (a^2+1) (P a l) := by rw [addP,norm_mul,s];grind only
  rw [sn] at k
  have z:=trace_mul_index a (2*i) l
  rw [show 2*i+l+l=2*(i+l) by omega,show 2*i+l=i+(i+l) by omega] at z
  grind only

private theorem next_id (a:Int) (i v:Nat)
    (s:norm (a^2+1) (P a i)= -1) :
    let l:=2*i+v
    let M:=T a (i+(i+l))
    let L:=T a l
    let V:=T a v
    let e:=norm (a^2+1) (P a v)
    let N:=1+T a i*T a (i+(i+l)+(i+l))
    64*N-(8*M-4*L-V)^2=8*e*T a (4*i)+28*e*T a (2*i)-4*T a (2*v+2*i)-V^2-8*e+32*(2-e) := by
  dsimp only
  have id:=correction_id a i (2*i+v) s
  have sn : norm (a^2+1) (P a (2*i+v))=norm (a^2+1) (P a v) := by rw [addP,norm_mul,norm_even]; grind only
  rw [sn] at id
  have z:=double_trace a (2*i+v);rw [sn] at z
  have x:=trace_mul_index a (4*i) v;have y:=trace_mul_index a (2*i) v
  rw [show 4*i+v+v=2*(2*i+v) by omega,show 4*i+v=i+(i+(2*i+v)) by omega] at x
  rw [show 2*i+v+v=2*v+2*i by omega] at y
  grind only

private theorem firstZone (a : Int) (ha : 1≤a) (i n : Nat) (_hi : 0<i) (hn : 0<n)
    (bound : n≤i) (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw : 0≤w) :
    1+T a i*T a (i+n+n)≠w^2 := by
  have p:=(pos a ha (i+n)).1
  have z:=middle_id a i n si
  have m:=mono a ha (i:=2*n) (j:=i+n) (by omega)
  have s2:=sizes a ha 1 (norm_odd a 0)
  change 3≤T a 2 ∧ 17≤T a 4 ∧ 5*T a 2≤T a 4 at s2
  have low : 3≤T a (2*n) := by have q:=mono a ha (i:=2) (j:=2*n) (by omega);omega
  have strict : 2+norm (a^2+1) (P a n)<T a (2*n) := by
    by_cases h : n=1
    · subst n;have q:=norm_odd a 0;change norm (a^2+1) (P a 1)= -1 at q;omega
    · have q:=mono a ha (i:=4) (j:=2*n) (by omega)
      rcases sign_cases a n with v|v <;> omega
  apply middleGap (T a (i+n)) _ (T a (2*n)) (2+norm (a^2+1) (P a n)) w hw p low (by omega) _ z strict
  rcases sign_cases a n with v|v <;> omega

private theorem secondZone (a:Int) (ha:1≤a) (i l:Nat) (hi:0<i) (hl:0<l) (endp:l≤2*i)
    (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw:0≤w) :
    1+T a i*T a (i+(i+l)+(i+l))≠w^2 := by
  have ww:=double_trace a i;rw [si] at ww
  apply firstCorrection (T a (i+(i+l))) (T a l) (T a i) (T a (2*i)) _ w
    (norm (a^2+1) (P a l)) hw
    (double_le a ha hl (by omega)) (pos a ha l).1 (pos a ha i).1 (by omega)
    (double_le a ha (by omega) (by omega)) (square_le a ha (by omega)) (sign_cases a l) (correction_id a i l si)

private theorem thirdZone (a:Int) (ha:1≤a) (i v:Nat) (hi:0<i) (hv:0<v) (endp:v≤2*i)
    (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw:0≤w) :
    let l:=2*i+v
    1+T a i*T a (i+(i+l)+(i+l))≠w^2 := by
  dsimp only
  let m:=i+(i+(2*i+v))
  have ht:=sizes a ha i si
  have hT : 2*T a (4*i)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  have g1: 2*T a (2*i+v)≤T a (2*i+v+1) := double_le a ha (by omega) (by omega)
  have g2: 2*T a (2*i+v+1)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  have v1: 2*T a v≤T a (v+1) := double_le a ha hv (by omega)
  have v2: 2*T a (v+1)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  apply secondCorrection (T a m) (T a (2*i+v)) (T a v) (T a (4*i)) (T a (2*i))
    (T a (2*v+2*i)) _ w (norm (a^2+1) (P a v)) hw (pos a ha v).1 (by omega) (by omega) (by omega)
    (square_le a ha (by dsimp [m];omega)) hT ht.2.2 ht.2.1 ht.1
    ⟨by have p:=(pos a ha (2*v+2*i)).1;omega, mono a ha (by dsimp [m];omega)⟩
    (sign_cases a v) (sign_odd_trace a v) (next_id a i v si)

theorem elevenfold (a:Int) (ha:1≤a) (i j : Nat) (oi:i%2=1) (oj:j%2=1) (lt:i<j) (le:j≤11*i)
    (w:Nat) : 1+T a i*T a j≠(w:Int)^2 := by
  let n:=(j-i)/2
  have eq : j=i+n+n := by dsimp [n];omega
  have si : norm (a^2+1) (P a i)= -1 := by have h:=norm_odd a (i/2);rw [show 2*(i/2)+1=i by omega] at h;exact h
  have hw : 0≤(w:Int) := by omega
  by_cases h:n≤i
  · rw [eq];exact firstZone a ha i n (by omega) (by omega) h si w hw
  by_cases k:n≤3*i
  · let l:=n-i
    have y : n=i+l := by dsimp [l];omega
    rw [eq,y];exact secondZone a ha i l (by omega) (by dsimp [l];omega) (by dsimp [l];omega) si w hw
  · let v:=n-3*i
    have y : n=i+(2*i+v) := by dsimp [v];omega
    rw [eq,y];exact thirdZone a ha i v (by omega) (by dsimp [v];omega) (by dsimp [v];omega) si w hw

#print axioms elevenfold
end NegativePell
