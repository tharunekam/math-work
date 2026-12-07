prelude
import OrdinaryRulerGap
import Init.Omega
import Init.RCases

namespace Erdos39.PeakExtension
open OrdinaryRulerGap PrimeOrderKernel

def Ruler (A : Nat → Prop) : Prop :=
  ∀ {x y u v}, A x → A y → A u → A v → x<y → u<v → y-x=v-u → x=u ∧ y=v

def base (p : Nat) := (2*p)*p
def point (p i : Nat) := base p+mark p i
def New (p x : Nat) : Prop := ∃ i<p, x=point p i

theorem point_bounds {p i : Nat} (hi : i<p) :
    base p≤point p i ∧ point p i+p<2*base p := by
  have h := Nat.mul_le_mul_left (2*p) (show i+1≤p by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hr := Nat.mod_lt (i*i) (show 0<p by omega)
  unfold point mark base
  omega

theorem point_inc {p i j : Nat} (hp : 0<p) (h : i<j) : point p i+p<point p j := by
  have h' := gap hp h
  unfold point
  omega

private theorem ranks_lt {p i j : Nat} (hp : 0<p) (h : point p i<point p j) : i<j := by
  by_cases he : j≤i
  · have hh := mono (p:=p) hp he
    unfold point at h; omega
  · omega

private theorem new_bounds {p x : Nat} (h : New p x) : base p≤x ∧ x+p<2*base p := by
  obtain ⟨i,hi,rfl⟩ := h
  exact point_bounds hi

private theorem new_gap {p x y : Nat} (hx : New p x) (hy : New p y) (h : x<y) :
    p<y-x ∧ y-x+p<base p := by
  have hs := new_bounds hx
  have he := new_bounds hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  have hi := point_inc (p:=p) (by omega) (ranks_lt (by omega) h)
  omega

private theorem new_ruler {p : Nat} (hp : PrimeDivisors p) (h₂ : 2<p) : Ruler (New p) := by
  intro x y u v hx hy hu hv hxy huv he
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  obtain ⟨k,hk,rfl⟩ := hu
  obtain ⟨l,hl,rfl⟩ := hv
  have hij := ranks_lt (by omega) hxy
  have hkl := ranks_lt (by omega) huv
  unfold point at he
  have eq : mark p j-mark p i=mark p l-mark p k := by omega
  obtain ⟨rfl,rfl⟩ := unique hp h₂ hj hi hk hij hkl eq
  exact ⟨rfl,rfl⟩

private theorem classify {A : Nat → Prop} {p x y : Nat}
    (hp : 2<p) (old : ∀ a, A a → a<p) (hx : A x ∨ New p x) (hy : A y ∨ New p y) (hxy : x<y) :
    (A x ∧ A y ∧ y-x<p) ∨
    (New p x ∧ New p y ∧ p<y-x ∧ y-x+p<base p) ∨
    (A x ∧ New p y ∧ base p<y-x+p) := by
  have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
  have hb : 2*p≤base p := by simpa only [base,Nat.mul_one] using h
  rcases hx with ax|nx <;> rcases hy with ay|ny
  · exact Or.inl ⟨ax,ay,by have := old y ay; omega⟩
  · exact Or.inr (Or.inr ⟨ax,ny,by have := old x ax; have := new_bounds ny; omega⟩)
  · have := new_bounds nx; have := old y ay; omega
  · exact Or.inr (Or.inl ⟨nx,ny,new_gap nx ny hxy⟩)

/-- Any bounded Sidon prefix can be kept while adjoining an entire prime
ruler below 4*p^2. The least new gap exceeds every old gap. -/
theorem extend {A : Nat → Prop} {p : Nat} (prime : PrimeDivisors p) (hp : 2<p)
    (old : ∀ a, A a → a<p) (ruler : Ruler A) : Ruler (fun x => A x ∨ New p x) := by
  intro x y u v hx hy hu hv hxy huv e
  have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
  have hb : 2*p≤base p := by simpa only [base,Nat.mul_one] using h
  rcases classify hp old hx hy hxy with ⟨ax,ay,h₁⟩|⟨nx,ny,h₁,h₂⟩|⟨ax,ny,h₁⟩ <;>
    rcases classify hp old hu hv huv with ⟨au,av,k₁⟩|⟨nu,nv,k₁,k₂⟩|⟨au,nv,k₁⟩
  · exact ruler ax ay au av hxy huv e
  · omega
  · omega
  · omega
  · exact new_ruler prime hp nx ny nu nv hxy huv e
  · omega
  · omega
  · omega
  · have l := old x ax
    have r := old u au
    by_cases lt : y<v
    · have := (new_gap ny nv lt).1; omega
    · by_cases gt : v<y
      · have := (new_gap nv ny gt).1; omega
      · omega

/-- Unique positive differences imply unique unordered sums, including doubles. -/
theorem sums {A : Nat → Prop} (hr : Ruler A) {a b u v : Nat}
    (ha : A a) (hb : A b) (hu : A u) (hv : A v) (e : a+b=u+v) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  by_cases h : a<u
  · obtain ⟨ex,ey⟩ := hr ha hu hv hb h (by omega) (by omega)
    exact Or.inr ⟨ex,ey.symm⟩
  · by_cases k : u<a
    · obtain ⟨ex,ey⟩ := hr hu ha hb hv k (by omega) (by omega)
      exact Or.inr ⟨ey,ex.symm⟩
    · exact Or.inl ⟨by omega,by omega⟩

end Erdos39.PeakExtension
