prelude
import FleetHelpers.MarkedDeletion
import Init.Data.List.Lemmas
namespace FleetHelpers.ThreeDeletionTwins
open FleetHelpers.MarkedDeletion

def twinsAway {α : Type} (a : α) (left right : α → α → Bool) : Prop :=
  ∀ i j, i≠a → j≠a → left i j=right i j

theorem glue {α : Type} {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (left right : α → α → Bool) (ha : twinsAway a left right)
    (hb : twinsAway b left right) (hc : twinsAway c left right) :
    ∀ i j, left i j=right i j := by
  intro i j
  by_cases ia : i=a
  · subst i
    by_cases jb : j=b
    · subst j; exact hc _ _ ac bc
    · exact hb _ _ ab jb
  · by_cases ja : j=a
    · subst j
      by_cases ib : i=b
      · subst i; exact hc _ _ bc ac
      · exact hb _ _ ib ab
    · exact ha _ _ ia ja

def high (cap : Nat) (f : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun v => decide (cap≤f v))

theorem budget {cap : Nat} (positive : 0<cap) (f : Nat → Nat) (xs : List Nat)
    (bounded : ∀ v∈xs, f v≤cap) :
    sumBy f xs ≤ xs.length*(cap-1)+(high cap f xs).length := by
  induction xs with
  | nil => simp [sumBy,high]
  | cons x xs ih =>
    have here := bounded x (by simp)
    have tail := ih (fun v hv => bounded v (List.mem_cons_of_mem x hv))
    by_cases hi : cap≤f x
    · simp only [sumBy,List.length_cons,Nat.succ_mul]
      have extra : (high cap f (x::xs)).length=(high cap f xs).length+1 := by simp [high,hi]
      omega
    · simp only [sumBy,List.length_cons,Nat.succ_mul]
      have extra : (high cap f (x::xs)).length=(high cap f xs).length := by simp [high,hi]
      omega

theorem necessaryMultiplicity (n : Nat) (p : Nat → Bool) (outside : List Nat) {cap M : Nat}
    (complete : uniform n (0::1::outside)=true) (positive : 0<cap)
    (first : deletion n p 0≤M) (second : deletion n p 1≤M)
    (outsideCap : ∀ v∈outside, deletion n p v≤cap) :
    (n-3)*edgeCount n p ≤ 2*M+outside.length*(cap-1)+(high cap (deletion n p) outside).length := by
  have total := fullDeletionSum n _ p complete
  have limit := budget positive (deletion n p) outside outsideCap
  change deletion n p 0 + (deletion n p 1 + sumBy (deletion n p) outside) = (n-3)*edgeCount n p at total
  omega

private theorem keepNodup (p : Nat → Bool) (xs : List Nat) (nd : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have sub := List.nodup_cons.mp nd
    have tail := ih sub.2
    cases h : p x with
    | false => simpa [h] using tail
    | true =>
      simpa [h,List.nodup_cons,tail] using
        (show x∉xs.filter p from fun hx => sub.1 ((List.mem_filter.mp hx).1))

theorem threeEntries (xs : List Nat) (nd : xs.Nodup) (size : 3≤xs.length) :
    ∃ a∈xs, ∃ b∈xs, ∃ c∈xs, a≠b ∧ a≠c ∧ b≠c := by
  cases xs with
  | nil => simp at size
  | cons a xs =>
    cases xs with
    | nil => simp at size
    | cons b xs =>
      cases xs with
      | nil => simp at size
      | cons c xs =>
        have na := (List.nodup_cons.mp nd).1
        have nb := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
        refine ⟨a,by simp,b,by simp,c,by simp,?_,?_,?_⟩
        · intro same; exact na (by simp [same])
        · intro same; exact na (by simp [same])
        · intro same; exact nb (by simp [same])

theorem glueHigh (xs : List Nat) (nd : xs.Nodup) (cap : Nat) (f : Nat → Nat)
    (left right : Nat → Nat → Bool) (three : 3≤(high cap f xs).length)
    (onDeletion : ∀ v∈xs, cap≤f v → twinsAway v left right) : ∀ i j, left i j=right i j := by
  have nodup : (high cap f xs).Nodup := keepNodup _ _ nd
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := threeEntries _ nodup three
  have good (v : Nat) (hv : v∈high cap f xs) : twinsAway v left right := by
    have pair := List.mem_filter.mp hv
    exact onDeletion v pair.1 (by simpa using pair.2)
  exact glue ab ac bc left right (good a ha) (good b hb) (good c hc)

def outside (n : Nat) : List Nat := (List.range (n-2)).map (fun i => i+2)
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem uniform11 : uniform 11 (0::1::outside 11)=true := by decide +kernel

theorem at11 (p : Nat → Bool) (mass : 99≤edgeCount 11 p)
    (left : deletion 11 p 0≤75) (right : deletion 11 p 1≤75)
    (rest : ∀ v∈outside 11, deletion 11 p v≤72) :
    3≤(high 72 (deletion 11 p) (outside 11)).length := by
  have bound := necessaryMultiplicity 11 p (outside 11) uniform11 (by decide : 0<72) left right rest
  change 8*edgeCount 11 p≤789+(high 72 (deletion 11 p) (outside 11)).length at bound
  omega

theorem uniform12 : uniform 12 (0::1::outside 12)=true := by decide +kernel

theorem at12 (p : Nat → Bool) (mass : 132≤edgeCount 12 p)
    (left : deletion 12 p 0≤102) (right : deletion 12 p 1≤102)
    (rest : ∀ v∈outside 12, deletion 12 p v≤99) :
    4≤(high 99 (deletion 12 p) (outside 12)).length := by
  have bound := necessaryMultiplicity 12 p (outside 12) uniform12 (by decide : 0<99) left right rest
  change 9*edgeCount 12 p≤1184+(high 99 (deletion 12 p) (outside 12)).length at bound
  omega

theorem uniform13 : uniform 13 (0::1::outside 13)=true := by decide +kernel

theorem at13 (p : Nat → Bool) (mass : 172≤edgeCount 13 p)
    (left : deletion 13 p 0≤136) (right : deletion 13 p 1≤136)
    (rest : ∀ v∈outside 13, deletion 13 p v≤132) :
    7≤(high 132 (deletion 13 p) (outside 13)).length := by
  have bound := necessaryMultiplicity 13 p (outside 13) uniform13 (by decide : 0<132) left right rest
  change 10*edgeCount 13 p≤1713+(high 132 (deletion 13 p) (outside 13)).length at bound
  omega

#print axioms glue
#print axioms budget
#print axioms necessaryMultiplicity
#print axioms threeEntries
#print axioms glueHigh
#print axioms at11
#print axioms at12
#print axioms at13
end FleetHelpers.ThreeDeletionTwins
