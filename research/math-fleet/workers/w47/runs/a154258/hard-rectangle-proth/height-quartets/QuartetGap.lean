module
prelude
public import QuartetSpectrum
public import Init.Omega
import Init.RCases
import Init.ByCases
@[expose] public section
namespace SunA154258.QuartetGap
open SunA154258.HardRectangle SunA154258.QuartetCore

def Hit (K d : Nat) : Prop :=
  ∃ s t : Nat, 2≤s ∧ 2≤t ∧ s≤K ∧ t≤K ∧
    (fastFib s%2=1 ∨ fastFib t%2=1) ∧ Shift s t=d

private theorem step (i : Nat) : fastFib i ≤ fastFib (i+1) := by
  cases i with
  | zero => decide
  | succ i => change fastFib (i+1) ≤ fastFib i+fastFib (i+1); omega

private theorem mono {i j : Nat} (h : i≤j) : fastFib i ≤ fastFib j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (step _)

private theorem sides (r : Nat) :
    let b := fastFib (r+4)
    let c := fastFib (r+5)
    b*b+b*b+c ≤ c*c ∧ c≤b*b := by
  let a := fastFib (r+3)
  let b := fastFib (r+4)
  let c := fastFib (r+5)
  have e : c=a+b := fstep (r+3)
  have prev : b=fastFib (r+2)+a := fstep (r+2)
  have earlier : a=fastFib (r+1)+fastFib (r+2) := fstep (r+1)
  have pos : 1≤fastFib (r+1) := mono (i := 1) (by omega)
  have ab : a≤b := step _
  have aa : 1≤a := by omega
  have bb : 2≤b := mono (i := 3) (by omega)
  have order : b+1≤a+a := by omega
  have sqb := Nat.mul_le_mul_left b order
  have sqa := Nat.mul_le_mul_left a aa
  have twice := Nat.mul_le_mul_left b bb
  change b*b+b*b+c ≤ c*c ∧ c≤b*b
  rw [e]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_two,Nat.mul_comm b a] at sqb sqa twice ⊢
  omega

/-- The strictly largest gap between consecutive admissible shifts in the
index box is attained exactly once, between F_(k-1)^2+F_k and F_k^2+1. -/
theorem unique_largest_gap (r : Nat) :
    let k := r+5
    let b := fastFib (r+4)
    let c := fastFib k
    let A := b*b+c
    let B := c*c+1
    Hit k A ∧ Hit k B ∧ A<B ∧
    (∀ d, Hit k d → d≤A ∨ B≤d) ∧
    (∀ l u, Hit k l → Hit k u → l<u → (∀ d, l<d → d<u → ¬Hit k d) →
      (l=A ∧ u=B) ∨ u-l<B-A) := by
  let k := r+5
  let b := fastFib (r+4)
  let c := fastFib k
  let A := b*b+c
  let B := c*c+1
  let T := 1+b*b
  have tk : r+4≤k := by dsimp [k]; omega
  have k2 : 2≤k := by dsimp [k]; omega
  have small : 1≤c := mono (i := 1) (by dsimp [k]; omega)
  have anchor {i : Nat} (hi : 2≤i) (hiK : i≤k) :
      Hit k (1+fastFib i*fastFib i) :=
    ⟨2,i,by decide,hi,k2,hiK,Or.inl (by decide),rfl⟩
  have aHit : Hit k A := by
    have parity : k%3≠0 ∨ (r+4)%3≠0 := by dsimp [k]; omega
    exact ⟨k,r+4,k2,by omega,Nat.le_refl _,tk,
      parity.imp (parity_three _).mpr (parity_three _).mpr,Nat.add_comm _ _⟩
  have bHit : Hit k B := by
    simpa only [B,c,Nat.add_comm] using anchor k2 (Nat.le_refl _)
  have tHit : Hit k T := anchor (by omega) tk
  have range {d : Nat} (h : Hit k d) : 2≤d ∧ d≤c*c+c ∧ (d≤A ∨ B≤d) := by
    obtain ⟨s,t,hs,ht,hsk,htk,_,eq⟩ := h
    unfold Shift at eq
    have s1 : 1≤fastFib s := mono (i := 2) hs
    have t1 : 1≤fastFib t := mono (i := 2) ht
    have sq1 : 1≤fastFib t*fastFib t := Nat.mul_le_mul t1 t1
    have sc : fastFib s ≤ c := mono hsk
    have tc : fastFib t ≤ c := mono htk
    have sqc := Nat.mul_le_mul tc tc
    refine ⟨by omega,by omega,?_⟩
    by_cases hlow : t≤r+4
    · have tb : fastFib t≤b := mono hlow
      have sqb := Nat.mul_le_mul tb tb
      left; dsimp only [A]; omega
    · have ti : t=k := by dsimp [k] at htk ⊢; omega
      rw [ti] at eq
      change fastFib s+c*c=d at eq
      right; dsimp only [B]; omega
  obtain ⟨wide,cc⟩ := sides r
  change b*b+b*b+c≤c*c at wide
  change c≤b*b at cc
  change Hit k A ∧ Hit k B ∧ A<B ∧ _
  refine ⟨aHit,bHit,by dsimp only [A,B]; omega,fun d h => (range h).2.2,?_⟩
  intro l u hl hu hlt gap
  obtain ⟨ll,lu,ls⟩ := range hl
  obtain ⟨ul,uu,us⟩ := range hu
  have avoid (d : Nat) (hd : Hit k d) : d≤l ∨ u≤d := by
    by_cases before : d≤l
    · exact Or.inl before
    · right
      by_cases after : u≤d
      · exact after
      · exact (gap d (by omega) (by omega) hd).elim
  have hT := avoid T tHit
  have hA := avoid A aHit
  have hB := avoid B bHit
  change (l=A ∧ u=B) ∨ u-l<B-A
  dsimp only [T,A,B,c,b,k] at *
  omega

#print axioms unique_largest_gap
end SunA154258.QuartetGap
