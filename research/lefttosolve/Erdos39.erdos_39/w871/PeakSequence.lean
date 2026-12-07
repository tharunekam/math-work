prelude
import PeakExtension
import Init.Data.List.Range
import Init.Data.List.Pairwise
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

namespace Erdos39.PeakSequence
open PeakExtension PrimeOrderKernel

def ManyPrimes := ∀ n : Nat, ∃ p, n<p ∧ PrimeDivisors p

structure Stage where
  cap : Nat
  marks : Nat → Prop
  bounded : ∀ x, marks x → x<cap
  ruler : Ruler marks

noncomputable def primeAt (many : ManyPrimes) (s : Stage) := Classical.choose (many (s.cap+2))

private theorem primeSpec (many : ManyPrimes) (s : Stage) :
    s.cap+2<primeAt many s ∧ PrimeDivisors (primeAt many s) :=
  Classical.choose_spec (many (s.cap+2))

private theorem largeBase {p : Nat} (hp : 2<p) : p<base p := by
  have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
  unfold base; rw [Nat.mul_one] at h; omega

noncomputable def advance (many : ManyPrimes) (s : Stage) : Stage :=
  let p := primeAt many s
  have h := primeSpec many s
  have hb := largeBase (p:=p) (by dsimp [p]; omega)
  { cap := 2*base p
    marks := fun x => s.marks x ∨ New p x
    bounded := by
      intro x hx
      rcases hx with hx|⟨i,hi,rfl⟩
      · have := s.bounded x hx; dsimp [p] at *; omega
      · have := point_bounds hi; omega
    ruler := extend h.2 (by omega)
      (fun a ha => by have := s.bounded a ha; omega) s.ruler }

noncomputable def stage (many : ManyPrimes) (s : Stage) : Nat → Stage
  | 0 => s
  | n+1 => advance many (stage many s n)

private theorem nested (many : ManyPrimes) (s : Stage) {n k x : Nat} (hn : n≤k)
    (h : (stage many s n).marks x) : (stage many s k).marks x := by
  induction k with
  | zero =>
    have eq : n=0 := by omega
    rwa [eq] at h
  | succ k ih =>
    by_cases eq : n=k+1
    · rwa [eq] at h
    · exact Or.inl (ih (by omega))

private theorem grows (many : ManyPrimes) (s : Stage) (n : Nat) : n≤(stage many s n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := primeSpec many (stage many s n)
    have hb := largeBase (p:=primeAt many (stage many s n)) (by omega)
    change n+1≤2*base (primeAt many (stage many s n))
    omega

private theorem initial_cap (many : ManyPrimes) (s : Stage) (n : Nat) :
    s.cap≤(stage many s n).cap := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := primeSpec many (stage many s n)
    have hb := largeBase (p:=primeAt many (stage many s n)) (by omega)
    change s.cap≤2*base (primeAt many (stage many s n))
    omega

private theorem preserve (many : ManyPrimes) (s : Stage) (n x : Nat)
    (hx : x<s.cap) (h : (stage many s n).marks x) : s.marks x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rcases h with prev|⟨i,hp,he⟩
    · exact ih prev
    · have h₁ := primeSpec many (stage many s n)
      have h₂ := largeBase (p:=primeAt many (stage many s n)) (by omega)
      have h₃ := initial_cap many s n
      have h₄ := (point_bounds hp).1
      omega

private theorem distinct (p start n : Nat) (hp : 0<p) :
    ((List.range' start n).map (point p)).Nodup := by
  induction n generalizing start with
  | zero => simp [List.range']
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro hh
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hh
    obtain ⟨i,_,hi⟩ := List.mem_range'.mp hk
    have := point_inc (p:=p) hp (show start<k by omega)
    omega

/-- One infinite Sidon set extends the entire initial prefix and contains
at least p marks through 4*p^2 for arbitrarily large p. -/
theorem infinite_peaks (many : ManyPrimes) (s : Stage) :
    ∃ A : Nat → Prop, (∀ x, s.marks x → A x) ∧ (∀ x, x<s.cap → A x → s.marks x) ∧ Ruler A ∧
      (∀ a, A a → ∀ b, A b → ∀ u, A u → ∀ v, A v → a+b=u+v →
        (a=u ∧ b=v) ∨ (a=v ∧ b=u)) ∧
      ∀ N : Nat, ∃ p>N, PrimeDivisors p ∧
        ∃ block : List Nat, block.Nodup ∧ block.length=p ∧ ∀ x∈block, A x ∧ x<4*p^2 := by
  let A x := ∃ n, (stage many s n).marks x
  have hr : Ruler A := by
    intro a b u v ha hb hu hv hab huv e
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨k,hk⟩ := hu
    obtain ⟨l,hl⟩ := hv
    let m := i+j+k+l
    exact (stage many s m).ruler (nested many s (k:=m) (by dsimp [m]; omega) hi)
      (nested many s (k:=m) (by dsimp [m]; omega) hj)
      (nested many s (k:=m) (by dsimp [m]; omega) hk)
      (nested many s (k:=m) (by dsimp [m]; omega) hl) hab huv e
  refine ⟨A,(fun x hx => ⟨0,hx⟩),(by intro x hx h; obtain ⟨n,hn⟩ := h; exact preserve many s n x hx hn),hr,fun _ ha _ hb _ hu _ hv e => sums hr ha hb hu hv e,?_⟩
  intro N
  let p := primeAt many (stage many s N)
  have h := primeSpec many (stage many s N)
  have hn := grows many s N
  have hp : N<p := by dsimp [p]; omega
  refine ⟨p,hp,h.2,(List.range' 0 p).map (point p),distinct p 0 p (by omega),by simp,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,he⟩ := List.mem_range'.mp hi
  have bound : i<p := by omega
  have b := (point_bounds bound).2
  have cap : 2*base p=4*p^2 := by
    simp only [base,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
    omega
  exact ⟨⟨N+1,Or.inr ⟨i,bound,rfl⟩⟩,by omega⟩

end Erdos39.PeakSequence
