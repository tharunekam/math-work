import PhysicalSevenGramCover
import PhysicalObserverTwelvePoints

namespace Erdos132.PhysicalSevenJoin
open Erdos132.GramProjection (Packet CoversWord)
open Erdos132.ObserverPatterns (Model NoCappedTwelve vertices pairs arrangementLabels)
open Erdos132.ObserverCharts (Point dist2)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit)

def AllModels (word : Nat) : List (List (Int × Int)) → Prop
  | [] => True
  | c::cs => NoCappedTwelve ⟨word,c⟩ ∧ AllModels word cs

theorem AllModels.member (word : Nat) (cs : List (List (Int × Int))) (all : AllModels word cs)
    (c : List (Int × Int)) (mem : c∈cs) : NoCappedTwelve ⟨word,c⟩ := by
  induction cs with
  | nil => simp at mem
  | cons first tail ih =>
    rcases List.mem_cons.mp mem with e|later
    · rw [e]
      exact all.1
    · exact ih all.2 later

/-- Input statement directly on the original twelve labeled Euclidean points.
The first seven carry the specified five old squared lengths, each of the
remaining original edges has one of six colors, and color five is the attained
global diameter. The cap applies to actual unordered pairs. -/
def NoTwelveWithCore (P : Packet) : Prop :=
  ∀ (sites : Nat → Plane) (r : Nat → ℝ) (spokes : Fin 5 → Nat → Nat)
    (mutual : Fin 5 → Fin 5 → Nat),
    (∀ c,c<6 → 0<r c) →
    (∀ c d,c<6 → d<6 → c≠d → r c≠r d) →
    0<sqDist (sites 0) (sites 1) →
    (∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 P.word i j)) →
    (∀ a i,i<7 → spokes a i<6) →
    (∀ a i,i<7 → sqDist (sites (7+a.val)) (sites i)=r (spokes a i)) →
    (∀ a b,mutual a b=mutual b a) →
    (∀ a b,a≠b → mutual a b<6 ∧ sqDist (sites (7+a.val)) (sites (7+b.val))=r (mutual a b)) →
    (∀ i j,i<12 → j<12 → sqDist (sites i) (sites j)≤r 5) →
    (∃ i j,i<12 ∧ j<12 ∧ sqDist (sites i) (sites j)=r 5) →
    (∀ c,c<6 → (pairs.map (fun e=>digit 7 P.word e.1 e.2) ++
      arrangementLabels (fun i=>vertices.map (spokes i)) mutual (List.finRange 5) []).count c≤15) → False

theorem original_twelve_impossible (P : Packet) (five : P.k=5) (chart : CoversWord P)
    (models : AllModels P.word P.centers) : NoTwelveWithCore P := by
  intro sites r s m positive distinct base core small seen symm edge maximum attained cap
  let B:=sqDist (sites 0) (sites 1)
  let ρ:=fun k=>r k/B
  obtain ⟨X,Y,_,_,_,_,metric,c,listed,bounds⟩:=chart sites r
    (fun i hi=>positive i (by omega)) (fun i j hi hj ne=>distinct i j (by omega) (by omega) ne) core
  let z:=fun i=>(X i,Y i)
  let p:=z
  let q:=fun j : Fin 5=>z (7+j.val)
  let M:Model:=⟨P.word,vertices.map c⟩
  have closed : NoCappedTwelve M := AllModels.member P.word P.centers models _ listed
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
    exact (ne_of_gt (div_pos (positive _ k) base)) h.symm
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
    obtain ⟨xl,xh,yl,yh⟩:=bounds i hi
    change ObserverInterval.Represents ObserverInterval.stride
      (ObserverInterval.pin ((vertices.map c).getD i (0,0))) (X i,Y i)
    rw [ObserverPatterns.map_vertices _ i hi]
    exact ⟨ObserverInterval.scaledCenter_rep ⟨xl,xh⟩,ObserverInterval.scaledCenter_rep ⟨yl,yh⟩⟩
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
    exact div_le_div_of_nonneg_right (maximum _ _ hi hj) base.le
  · obtain ⟨i,j,hi,hj,e⟩:=attained
    exact ⟨z i,z j,inTwelve i hi,inTwelve j hj,(distances _ _).trans (congrArg (fun v=>v/B) e)⟩
  · exact cap

end Erdos132.PhysicalSevenJoin
#print axioms Erdos132.PhysicalSevenJoin.original_twelve_impossible
