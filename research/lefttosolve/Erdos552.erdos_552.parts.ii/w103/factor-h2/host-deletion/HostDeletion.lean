import CutIncidence
import RegularOrders

/-! A bound on arbitrary deletions inside a fixed regular quadrilateral-free host. -/
namespace Ramsey552.HostDeletion
open CutIncidence EdgePentagons

private theorem total_mono (n : Nat) (f g : Nat→Int) (h : ∀i<n, f i≤g i) :
    total n f≤total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [total];omega

private theorem total_congr (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i=g i) :
    total n f=total n g :=
  Int.le_antisymm (total_mono n f g (fun i hi => Int.le_of_eq (h i hi)))
    (total_mono n g f (fun i hi => Int.le_of_eq (h i hi).symm))

private theorem total_const (n : Nat) (z : Int) : total n (fun _ => z)=(n:Int)*z := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem total_add (n : Nat) (f g : Nat→Int) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

private theorem total_swap (n m : Nat) (f : Nat→Nat→Int) :
    total n (fun i => total m (f i))=total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total];rw [total_const];simp
  | succ n ih => simp only [total];rw [total_add,←ih]

def sumF {n : Nat} (f : Fin n→Int) : Int :=
  total n (fun i => if h:i<n then f ⟨i,h⟩ else 0)

private theorem sum_mono {n : Nat} {f g : Fin n→Int} (h : ∀i,f i≤g i) : sumF f≤sumF g := by
  apply total_mono
  intro i hi;simp only [dif_pos hi];exact h _

private theorem sum_const (n : Nat) (z : Int) : sumF (fun _ : Fin n => z)=(n:Int)*z := by
  unfold sumF
  rw [total_congr n _ (fun _ => z) (fun i hi => by simp [hi]),total_const]

private theorem sum_add {n : Nat} (f g : Fin n→Int) :
    sumF (fun x=>f x+g x)=sumF f+sumF g := by
  unfold sumF;rw [←total_add];apply total_congr
  intro i hi;simp [hi]

private theorem sum_comm {s n : Nat} (f : Fin s→Fin n→Int) :
    sumF (fun i=>sumF (f i))=sumF (fun j=>sumF (fun i=>f i j)) := by
  let w := fun i j => if hi:i<s then if hj:j<n then f ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  calc
    _ = total s (fun i=>total n (w i)) := by
      apply total_congr;intro i hi;simp [hi,sumF,w]
    _ = _ := total_swap s n w
    _ = _ := by
      apply total_congr;intro j hj;simp [sumF,w,hj]

noncomputable def inc {V : Type} (G : Graph V) (u v : V) : Int := by
  classical exact if G.adj u v then 1 else 0

noncomputable def nbr {V : Type} {n : Nat} (G : Graph V) (u : V) (side : Fin n→V) : Int :=
  sumF (fun i=>inc G u (side i))

noncomputable def edges {V : Type} {s n : Nat} (G : Graph V) (a : Fin s→V) (b : Fin n→V) : Int :=
  sumF (fun i=>nbr G (a i) b)

theorem across {V : Type} {s n : Nat} (G : Graph V) (a : Fin s→V) (b : Fin n→V) :
    edges G a b=edges G b a := by
  unfold edges nbr
  rw [sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  unfold inc
  by_cases h : G.adj (a i) (b j)
  · simp [h,G.symm h]
  · have no : ¬G.adj (b j) (a i) := fun rev => h (G.symm rev)
    rw [if_neg h,if_neg no]

/-- The number E of ordered edges on s distinct deleted vertices satisfies the exact
integer form of the quadrilateral-free induced-edge bound. -/
theorem inside {V : Type} {s : Nat} (G : Graph V) (a : Fin s→V)
    (inj : ∀i j,a i=a j→i=j) : let E:=edges G a a; E*E≤(s:Int)*(E+(s:Int)*(s-1)) := by
  classical
  let B := fun i j : Nat => if hi:i<s then if hj:j<s then decide (G.adj (a ⟨i,hi⟩) (a ⟨j,hj⟩))
    else false else false
  have rect : RectangleFree s s B := by
    intro i j ij js u v uv vs iu iv ju jv
    have is : i<s := by omega
    have us : u<s := by omega
    simp [B,is,js,us,vs] at iu iv ju jv
    have diff : a ⟨i,is⟩ ≠ a ⟨j,js⟩ := by
      intro e
      exact Nat.ne_of_lt ij (show i=j from congrArg Fin.val (inj _ _ e))
    have eq := congrArg Fin.val (inj _ _ (G.unique diff iu ju iv jv))
    exact Nat.ne_of_lt uv (show u=v from eq)
  have quad := edgeQuadratic s s B rect
  have eq : edges G a a=total s (col s B) := by
    unfold edges nbr
    rw [sum_comm]
    apply total_congr
    intro j hj;simp only [dif_pos hj];apply total_congr
    intro i hi;simp [B,hi,hj,bit,inc]
  dsimp only;rw [eq];exact quad

/-- Here the kept vertices are the right summand. All hypotheses count actual
neighbors of the specified host G and of a spanning subgraph H on that summand. -/
theorem fixed_host {s n : Nat} (G : Graph (Sum (Fin s) (Fin n))) (H : Graph (Fin n))
    (d k : Int) (host : ∀x,nbr G x Sum.inl+nbr G x Sum.inr=d)
    (sub : ∀{i j},H.adj i j → G.adj (.inr i) (.inr j))
    (factor : ∀i,nbr H i id=k) :
    let E:=edges G Sum.inl Sum.inl
    (s:Int)*d ≤ E+(n:Int)*(d-k) ∧ E*E≤(s:Int)*(E+(s:Int)*(s-1)) := by
  let a : Fin s→Sum (Fin s) (Fin n) := Sum.inl
  let b : Fin n→Sum (Fin s) (Fin n) := Sum.inr
  have lower (i : Fin n) : k≤nbr G (b i) b := by
    rw [← factor i]
    apply sum_mono;intro j
    by_cases h : H.adj i j
    · simp [inc,id,b,h,sub h]
    · simp only [inc,id_eq,if_neg h];split <;> omega
  have remaining : edges G b a≤(n:Int)*(d-k) := by
    rw [←sum_const n (d-k)]
    apply sum_mono;intro i
    have pre := host (b i);have lo := lower i
    change nbr G (b i) a+nbr G (b i) b=d at pre
    omega
  have split : edges G a a+edges G a b=(s:Int)*d := by
    unfold edges;rw [←sum_add,←sum_const s d];congr 1;funext i;exact host _
  rw [across G a b] at split
  exact ⟨by change (s:Int)*d≤edges G a a+_;omega,
    inside G a (fun _ _ h => Sum.inl.inj h)⟩

/-- For an affine-sized host with p² vertices and degree p−1, put r=p−1−k.
If L² bounds the number s of deleted vertices and 2(L+2)≤p, then
s≤r(p+2L+4). This necessary condition only applies to subgraphs of this host. -/
theorem deletion_cap {p r s n E L : Int} (pr : 0≤r) (ss : 0≤s) (ll : 0≤L)
    (size : s+n=p*p) (sq : s≤L*L) (large : 2*(L+2)≤p)
    (boundary : s*(p-1)≤E+n*r) (edge : E*E≤s*(E+s*(s-1))) :
    s≤r*(p+2*(L+2)) := by
  have upper : E≤s*(L+1) := by
    by_cases ok : E≤s*(L+1)
    · exact ok
    · have sn := Int.mul_nonneg ss ll
      have pos := Int.mul_pos (show 0<E-s*(L+1) by omega)
        (show 0<E+s*(L+1)-s by grind)
      have extra := Int.mul_nonneg (Int.mul_nonneg ss ss) (show 0≤L*L+L-s+1 by omega)
      grind
  have sr := Int.mul_nonneg ss pr
  have transfer : n*r+s*r=r*(p*p) := by rw [←size];grind
  have algebra : (p-(L+2))*s=s*(p-1)-s*(L+1) := by grind
  have base : (p-(L+2))*s≤r*(p*p) := by rw [algebra,←transfer];omega
  by_cases ok : s≤r*(p+2*(L+2))
  · exact ok
  · have positive := Int.mul_pos (show 0<p-(L+2) by omega)
      (show 0<s-r*(p+2*(L+2)) by omega)
    have ext := Int.mul_nonneg (Int.mul_nonneg pr (show 0≤L+2 by omega))
      (show 0≤p-2*(L+2) by omega)
    grind

/-- The same edge inequality gives the elementary order lower bound for any
nonempty k-regular quadrilateral-free graph. -/
theorem small_order {n : Nat} (H : Graph (Fin n)) (k : Int) (pos : 0<n)
    (factor : ∀i,nbr H i id=k) : k*(k-1)+1≤(n:Int) := by
  have count : edges H id id=(n:Int)*k := by
    unfold edges
    rw [←sum_const n k]
    congr 1;funext i;exact factor i
  have quad := inside H id (fun _ _ e => e)
  dsimp only at quad
  rw [count] at quad
  by_cases ok : k*(k-1)+1≤(n:Int)
  · exact ok
  · have bad := Int.mul_pos (Int.mul_pos (by omega : 0<(n:Int)) (by omega : 0<(n:Int)))
      (show 0<k*(k-1)+1-n by omega)
    grind

/-- The large induced factor itself bounds the unknown s needed for deletion_cap.
L can be taken as the ceiling square root of (2r+3)p. -/
theorem affine_host_cap {s n : Nat} (G : Graph (Sum (Fin s) (Fin n))) (H : Graph (Fin n))
    (p r L : Int) (pr : 0≤r) (ll : 0≤L) (pos : 0<n) (size : (s:Int)+n=p*p)
    (host : ∀x,nbr G x Sum.inl+nbr G x Sum.inr=p-1)
    (sub : ∀{i j},H.adj i j → G.adj (.inr i) (.inr j))
    (factor : ∀i,nbr H i id=p-1-r)
    (sq : (2*r+3)*p≤L*L) (large : 2*(L+2)≤p) :
    (s:Int)≤r*(p+2*(L+2)) := by
  have order := small_order H _ pos factor
  have nonneg := Int.mul_nonneg (show 0≤r+1 by omega) (show 0≤r+2 by omega)
  have cap : (s:Int)≤L*L := by grind
  have bounds := fixed_host G H _ _ host sub factor
  apply deletion_cap pr (by omega) ll size cap large _ bounds.2
  have eq : (p-1)-(p-1-r)=r := by omega
  simpa only [eq] using bounds.1

#print axioms small_order
#print axioms affine_host_cap
#print axioms inside
#print axioms fixed_host
#print axioms deletion_cap
end Ramsey552.HostDeletion
