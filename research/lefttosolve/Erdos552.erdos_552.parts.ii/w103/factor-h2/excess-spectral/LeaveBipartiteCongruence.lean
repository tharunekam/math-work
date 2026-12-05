import LeaveBipartite

/-! Handshaking inside a bipartite-leave color class sharpens the arithmetic obstruction. -/
namespace Ramsey552.LeaveBipartiteCongruence
open EdgePentagons RegularOrders HostDeletion LeaveMatrix LeaveAction LeaveCutEnergy LeaveBipartite

private theorem handshake {n} (G : Graph (Fin n)) (u : Fin n→Int) :
    ∃e:Int,dot u (act (inc G) u)=2*e := by
  let F (i j : Fin n):=u i*inc G i j*u j
  let lower (i j : Fin n) := if i.val<j.val then F i j else 0
  let e := sumF (fun i=>sumF (lower i))
  have sym (i j : Fin n) : F i j=F j i := by dsimp [F];rw [inc_symmetric G i j];grind +ring
  have pt (i j : Fin n) : u i*(inc G i j*u j)=lower i j+lower j i := by
    by_cases lt:i.val<j.val
    · have rev:¬j.val<i.val:=by omega
      simp [lower,lt,rev,F];grind +ring
    · by_cases gt:j.val<i.val
      · simp only [lower,lt,gt,if_false,if_true,Int.zero_add]
        rw [←sym];dsimp [F];grind +ring
      · have eq:i=j:=Fin.ext (by omega)
        subst j;simp [lower,F,inc,G.loopless]
  have row (i : Fin n) : u i*act (inc G) u i=sumF (lower i)+sumF (fun j=>lower j i) := by
    unfold act;rw [←sum_left_mul,congrArg sumF (funext (pt i)),sum_add]
  refine ⟨e,?_⟩
  unfold dot
  rw [congrArg sumF (funext row),sum_add,show sumF (fun i=>sumF (fun j=>lower j i))=e from sum_exchange _]
  change e+e=2*e;omega

private theorem arithmetic (n k a s e : Int) (size:2*s=n)
    (square:a*a=n-k*k+2*k-2) (ka:k%2=0) (aa:a%2=0) (deg:(k+a)*s=4*e) :
    n%16=(2*k+2)%16 := by
  let h:=k/2
  let j:=a/2
  have kh:k=2*h:=by dsimp [h];omega
  have aj:a=2*j:=by dsimp [j];omega
  let t:=h*h-h+j*j
  have ord:n=4*t+2:=by dsimp [t];rw [kh,aj] at square;grind +ring
  have st:s=2*t+1:=by omega
  let b:=e-(h+j)*t
  have sumEq:k+a=4*b:=by
    dsimp [b];rw [st,kh,aj] at deg;grind +ring
  have heven:(h*(h-1))%2=0 := by
    rw [Int.mul_emod]
    by_cases par : h%2=0
    · rw [par];simp
    · have other : (h-1)%2=0 := by omega
      rw [other];simp
  let l:=(h*(h-1))/2
  have hl:h*(h-1)=2*l:=by dsimp [l];omega
  have ao:a=4*b-2*h:=by omega
  have diff:n=2*k+2+16*(l+b*(b-h)) := by
    rw [kh,ao] at square
    rw [kh]
    grind +ring
  omega

/-- For every even degree, a bipartite zero-codegree leave above k² forces n ≡ 2k+2 mod 16. -/
theorem modulo16 {n k} (G : Graph (Fin n)) (reg : Degree G k) (pos : 0<k)
    (even : k%2=0) (above:k*k<n) (side : Fin n→Bool) (bip : ∀i j,Leave G i j→side i≠side j) :
    (n:Int)%16=(2*(k:Int)+2)%16 := by
  obtain ⟨a,eig,square,parity,balance⟩:=LeaveBipartite.square G reg pos above side bip
  let u:=fun i=>bit (side i)
  let s:=sumF u
  have bal : 2*s=(n:Int) := by
    change sumF (fun i=>2*u i-1)=0 at balance
    rw [sum_sub,sum_left_mul,sum_const] at balance
    change 2*sumF u=(n:Int);omega
  have each (i : Fin n) : 2*(u i*act (inc G) u i)=((k:Int)+a)*u i := by
    have ex (j : Fin n) : inc G i j*sign (side j)=2*(inc G i j*u j)-inc G i j := by
      dsimp [sign,u];grind +ring
    have id:=eig i
    unfold act at id
    rw [congrArg sumF (funext ex),sum_sub,sum_left_mul,
      show sumF (inc G i)=(k:Int) from HostDegrees.degree_fin G reg i] at id
    change 2*act (inc G) u i-(k:Int)=a*(2*u i-1) at id
    rcases Classical.em (side i=true) with yes|no
    · have ui:u i=1:=by simp [u,yes,bit]
      rw [ui] at id ⊢;grind +ring
    · have ui:u i=0:=by simp [u,no,bit]
      rw [ui];grind +ring
  have total:=congrArg sumF (funext each)
  simp only [sum_left_mul] at total
  obtain ⟨e,edges⟩:=handshake G u
  change 2*dot u (act (inc G) u)=((k:Int)+a)*s at total
  rw [edges] at total
  apply arithmetic n k a s e bal square (by omega) (by omega)
  omega

#print axioms modulo16
end Ramsey552.LeaveBipartiteCongruence
