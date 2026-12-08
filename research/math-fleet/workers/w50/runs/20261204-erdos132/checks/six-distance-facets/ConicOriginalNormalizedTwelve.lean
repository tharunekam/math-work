import PhysicalObserverTwelvePoints
import PlanarGram

namespace Erdos132.ConicTwelve
open Erdos132.ObserverPatterns (Model NoCappedTwelve vertices pairs arrangementLabels)
open Erdos132.ObserverCharts (Point dist2)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit)

/-- The normalizing edge need not use original site indices zero and one.
A single positive distance scale and one common Cartesian chart preserve
all sixty-six labels, their counts and the attained sixth diameter. -/
theorem original_box_impossible (M : Model) (closed : NoCappedTwelve M)
    (sites : Nat → Plane) (r : Nat → ℝ) (s : Fin 5 → Nat → Nat) (m : Fin 5 → Fin 5 → Nat)
    (B : ℝ) (positiveScale : 0<B) (X Y : Nat → ℝ)
    (metric : ∀ i j,(X i-X j)^2+(Y i-Y j)^2=sqDist (sites i) (sites j)/B)
    (coordinate : ∀ i,i<7 → ObserverInterval.Represents ObserverInterval.stride
      (ObserverPatterns.site M i) (X i,Y i))
    (positive : ∀ c,c<6 → 0<r c)
    (core : ∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 M.word i j))
    (small : ∀ a i,i<7 → s a i<6)
    (seen : ∀ a i,i<7 → sqDist (sites (7+a.val)) (sites i)=r (s a i))
    (symm : ∀ a b,m a b=m b a)
    (edge : ∀ a b,a≠b → m a b<6 ∧ sqDist (sites (7+a.val)) (sites (7+b.val))=r (m a b))
    (maximum : ∀ i j,i<12 → j<12 → sqDist (sites i) (sites j)≤r 5)
    (attained : ∃ i j,i<12 ∧ j<12 ∧ sqDist (sites i) (sites j)=r 5)
    (cap : ∀ c,c<6 → (pairs.map (fun e=>digit 7 M.word e.1 e.2) ++
      arrangementLabels (fun i=>vertices.map (s i)) m (List.finRange 5) []).count c≤15) : False := by
  let ρ:=fun k=>r k/B
  let z:=fun i=>(X i,Y i)
  let p:=z
  let q:=fun j : Fin 5=>z (7+j.val)
  have distances (i j : Nat) : dist2 (z i) (z j)=sqDist (sites i) (sites j)/B := metric i j
  have qInjective : Function.Injective q := by
    intro i j eq
    by_contra ne
    obtain ⟨k,e⟩:=edge i j ne
    have h:=distances (7+i.val) (7+j.val)
    change dist2 (q i) (q j)=_ at h
    rw [eq,e] at h
    have z0 : dist2 (q j) (q j)=0 := by simp [dist2]
    rw [z0] at h
    exact (ne_of_gt (div_pos (positive _ k) positiveScale)) h.symm
  have inPlane (u : Point) (hu : ObserverPatterns.among p q u) : ∃ i,i<12 ∧ z i=u := by
    rcases hu with ⟨i,xi⟩|⟨j,yj⟩
    · exact ⟨i.val,by have v:=i.isLt; omega,xi⟩
    · exact ⟨7+j.val,by have v:=j.isLt; omega,yj⟩
  have inTwelve (i : Nat) (hi : i<12) : ObserverPatterns.among p q (z i) := by
    by_cases old:i<7
    · exact Or.inl ⟨⟨i,old⟩,rfl⟩
    · let j : Fin 5:=⟨i-7,by omega⟩
      have eq : 7+j.val=i := by dsimp [j]; omega
      exact Or.inr ⟨j,congrArg z eq⟩
  apply closed p q ρ s m qInjective
  · intro i hi
    exact coordinate i hi
  · intro e mem
    obtain ⟨i,j⟩:=ObserverPatterns.pair_limits e mem
    have order : pairs.all (fun t=>decide (t.1<t.2))=true := by decide
    have off : e.1<e.2 := of_decide_eq_true (List.all_eq_true.mp order e mem)
    exact (distances _ _).trans (congrArg (fun v=>v/B) (core _ _ i j off.ne))
  · exact small
  · intro a i hi
    exact (distances _ _).trans (congrArg (fun v=>v/B) (seen a i hi))
  · exact symm
  · intro a b ne
    obtain ⟨col,e⟩:=edge a b ne
    exact ⟨col,(distances _ _).trans (congrArg (fun v=>v/B) e)⟩
  · intro x y hx hy
    obtain ⟨i,hi,xi⟩:=inPlane x hx
    obtain ⟨j,hj,yj⟩:=inPlane y hy
    rw [←xi,←yj,distances]
    exact div_le_div_of_nonneg_right (maximum _ _ hi hj) positiveScale.le
  · obtain ⟨i,j,hi,hj,e⟩:=attained
    exact ⟨z i,z j,inTwelve i hi,inTwelve j hj,(distances _ _).trans (congrArg (fun v=>v/B) e)⟩
  · exact cap

end Erdos132.ConicTwelve
#print axioms Erdos132.ConicTwelve.original_box_impossible
