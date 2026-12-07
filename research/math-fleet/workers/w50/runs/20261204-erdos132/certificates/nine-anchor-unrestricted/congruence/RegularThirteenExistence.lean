import RegularTargetModel
import RegularThirteenEuclidean

namespace Erdos132.RegularThirteenExistence

open Erdos132.PlanarGram (Plane)
open Erdos132.RegularPathRigidity
open Erdos132.RegularThirteenWords
open Erdos132.RegularThirteenPhysical (toPlane actualWord)

def position (r : Row) (i : Fin 13) : Fin 13 :=
  ⟨(r.rotation.getD i.val 13)%13,Nat.mod_lt _ (by decide)⟩

/-- The ordinary Euclidean coordinates realize every printed label and distinguish the
labels on the stated finite palette. -/
def Realizable (r : Row) (k : Nat) : Prop :=
  ∃ p : Fin 13 ↪ Plane, ∃ d : Nat → ℝ, (∀ a<k,∀ b<k,d a=d b → a=b) ∧ actualWord r p d

theorem increasing_pair (r : Row) {z : ℂ} (unit : ‖z‖=1) (period : z^r.polygonOrder=1)
    (large : if r.hasCenter then 12≤r.polygonOrder else 13≤r.polygonOrder)
    (center : r.hasCenter=true → rimLength z r.polygonOrder r.centerLabel=1)
    {i j : Fin 13} (lt : i<j) :
    ‖modelSite z r.hasCenter i-modelSite z r.hasCenter j‖=
      rimLength z r.polygonOrder (sector r i.val j.val) := by
  have less : i.val<j.val := lt
  have hi := i.isLt
  have hj := j.isLt
  cases flag : r.hasCenter with
  | false =>
    have m : 13≤r.polygonOrder := by simpa [flag] using large
    simpa [modelSite,sector,flag,min_eq_left less.le,max_eq_right less.le]
      using rim_pair unit period less (by omega : j.val<r.polygonOrder)
  | true =>
    have m : 12≤r.polygonOrder := by simpa [flag] using large
    have ai : i.val≠12 := by omega
    by_cases bj : j.val=12
    · simpa [modelSite,sector,flag,ai,bj,norm_pow,unit] using (center flag).symm
    · simpa [modelSite,sector,flag,ai,bj,min_eq_left less.le,max_eq_right less.le]
        using rim_pair unit period less (by omega : j.val<r.polygonOrder)

theorem distinct_pair (r : Row) {z : ℂ} (unit : ‖z‖=1) (period : z^r.polygonOrder=1)
    (large : if r.hasCenter then 12≤r.polygonOrder else 13≤r.polygonOrder)
    (center : r.hasCenter=true → rimLength z r.polygonOrder r.centerLabel=1)
    {i j : Fin 13} (ne : i≠j) :
    ‖modelSite z r.hasCenter i-modelSite z r.hasCenter j‖=
      rimLength z r.polygonOrder (sector r i.val j.val) := by
  rcases lt_or_gt_of_ne ne with ij | ji
  · exact increasing_pair r unit period large center ij
  · rw [norm_sub_rev]
    have symmetric : sector r i.val j.val=sector r j.val i.val := by
      simp only [sector,Bool.or_comm (i.val==12) (j.val==12),min_comm i.val j.val,max_comm i.val j.val]
    rw [symmetric]
    exact increasing_pair r unit period large center ji

theorem thirteen_palette {z : ℂ} (unit : ‖z‖=1) (period : z^13=1)
    (power : ∀ a<13,∀ b<13,z^a=z^b → a=b) :
    Function.Injective (fun a : Fin 7 => rimLength z 13 a.val) := by
  intro a b eq
  have ha := a.isLt
  have hb := b.isLt
  by_cases smallA : a.val<6
  · by_cases smallB : b.val<6
    · have equal : (⟨a.val,smallA⟩ : Fin (13/2))=⟨b.val,smallB⟩ :=
        rim_palette_injective unit power eq
      exact Fin.ext (congrArg Fin.val equal)
    · have chord : ‖z^(a.val+1)-1‖=1 := by
        simpa [rimLength,smallA,smallB] using eq
      exact False.elim (thirteen_spoke unit period power (by omega) (by omega : a.val+1<13) chord)
  · by_cases smallB : b.val<6
    · have chord : ‖z^(b.val+1)-1‖=1 := by
        simpa [rimLength,smallA,smallB] using eq.symm
      exact False.elim (thirteen_spoke unit period power (by omega) (by omega : b.val+1<13) chord)
    · exact Fin.ext (by omega)

def RowChecks (r : Row) (k : Nat) : Prop :=
  (∀ i j : Fin 13,position r i=position r j → i=j) ∧
  (∀ i : Fin k,r.labelMap.getD i.val 8<k) ∧
  (∀ i j : Fin k,r.labelMap.getD i.val 8=r.labelMap.getD j.val 8 → i=j) ∧
  (∀ i j : Fin 13,i<j →
    r.labelMap.getD (digit r.word i.val j.val) 8=sector r (position r i).val (position r j).val)

instance (r : Row) (k : Nat) : Decidable (RowChecks r k) := by
  unfold RowChecks
  infer_instance

theorem realize (r : Row) (k : Nat) (checked : RowChecks r k) {z : ℂ}
    (unit : ‖z‖=1) (period : z^r.polygonOrder=1)
    (power : ∀ a<r.polygonOrder,∀ b<r.polygonOrder,z^a=z^b → a=b)
    (large : if r.hasCenter then 12≤r.polygonOrder else 13≤r.polygonOrder)
    (center : r.hasCenter=true → rimLength z r.polygonOrder r.centerLabel=1)
    (distinct : Function.Injective (fun a : Fin k => rimLength z r.polygonOrder a.val)) :
    Realizable r k := by
  obtain ⟨perm,inside,labels,edges⟩ := checked
  let q (i : Fin 13) := modelSite z r.hasCenter (position r i)
  let p : Fin 13 ↪ Plane := ⟨fun i => toPlane (q i),by
    intro i j eq
    exact perm i j (model_injective unit power _ large (toPlane.injective eq))⟩
  let d (a : Nat) := rimLength z r.polygonOrder (r.labelMap.getD a 8)
  refine ⟨p,d,?_,?_⟩
  · intro a ha b hb eq
    let A : Fin k := ⟨a,ha⟩
    let B : Fin k := ⟨b,hb⟩
    have h : (⟨r.labelMap.getD a 8,inside A⟩ : Fin k)=⟨r.labelMap.getD b 8,inside B⟩ :=
      distinct eq
    exact congrArg Fin.val (labels A B (congrArg Fin.val h))
  · intro i j lt
    have ne : position r i≠position r j := fun eq => lt.ne (perm i j eq)
    change dist (toPlane (q i)) (toPlane (q j))=_
    rw [toPlane.dist_map,dist_eq_norm]
    exact (distinct_pair r unit period large center ne).trans
      (congrArg (rimLength z r.polygonOrder) (edges i j lt).symm)

theorem orbit151_realizable : Realizable orbit151 6 := by
  obtain ⟨z,u,per,pow⟩ := stock_root 12 (by decide)
  apply realize orbit151 6 (by decide +kernel) u per pow (by decide)
  · intro _
    change ‖z^2-1‖=1
    exact twelve_spoke u per pow
  · exact rim_palette_injective u pow

theorem orbit213_realizable : Realizable orbit213 7 := by
  obtain ⟨z,u,per,pow⟩ := stock_root 13 (by decide)
  apply realize orbit213 7 (by decide +kernel) u per pow (by decide)
  · intro _
    rfl
  · exact thirteen_palette u per pow

theorem orbit214_realizable : Realizable orbit214 6 := by
  obtain ⟨z,u,per,pow⟩ := stock_root 13 (by decide)
  apply realize orbit214 6 (by decide +kernel) u per pow (by decide)
  · intro h
    contradiction
  · exact rim_palette_injective u pow

end Erdos132.RegularThirteenExistence
#print axioms Erdos132.RegularThirteenExistence.increasing_pair
#print axioms Erdos132.RegularThirteenExistence.distinct_pair
#print axioms Erdos132.RegularThirteenExistence.thirteen_palette
#print axioms Erdos132.RegularThirteenExistence.realize
#print axioms Erdos132.RegularThirteenExistence.orbit151_realizable
#print axioms Erdos132.RegularThirteenExistence.orbit213_realizable
#print axioms Erdos132.RegularThirteenExistence.orbit214_realizable
