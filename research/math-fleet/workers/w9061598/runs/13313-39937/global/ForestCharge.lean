prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Find
import Init.Data.List.Erase

/-! An additive version of the supplier charges used by @csjune and the
canonical 223-family forest. Clearing the individual denominators permits exact
accounting in Nat and a sharper uniform factor for finite cardinalities. -/
namespace E1052ForestCharge

private theorem edge_bound {p q l weightP weightQ : Nat} (hl : 0 < l) (hp : l ≤ p)
    (hq : 2*p ≤ q+1) (weights : p*weightP = q*weightQ) :
    (2*l-1)*weightQ ≤ l*weightP := by
  have e := Nat.mul_le_mul_left l hq
  rw [Nat.mul_add,Nat.mul_one] at e
  have eq : (2*l-1)*p+p = l*(2*p) := by
    have a : 2*l-1+1 = 2*l := by omega
    calc (2*l-1)*p+p = ((2*l-1)+1)*p := by rw [Nat.add_mul,Nat.one_mul]
         _ = l*(2*p) := by rw [a]; simp only [Nat.mul_left_comm,Nat.mul_comm]
  have hcore : (2*l-1)*p ≤ l*q := by omega
  have scaled := Nat.mul_le_mul_right weightQ hcore
  have left : ((2*l-1)*p)*weightQ = p*((2*l-1)*weightQ) := by simp only [Nat.mul_left_comm,Nat.mul_comm]
  have right : (l*q)*weightQ = p*(l*weightP) := by
    calc (l*q)*weightQ = l*(q*weightQ) := Nat.mul_assoc _ _ _
         _ = l*(p*weightP) := by rw [weights]
         _ = p*(l*weightP) := by simp only [Nat.mul_left_comm]
  rw [left,right] at scaled
  exact Nat.le_of_mul_le_mul_left scaled (by omega)

def weightSum (weight : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => weight x + weightSum weight xs

theorem erase_weight (weight : Nat → Nat) (a : Nat) (xs : List Nat) (ha : a ∈ xs) :
    weightSum weight xs = weight a + weightSum weight (xs.erase a) := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases h : b = a
    · subst b
      simp [weightSum]
    · have hrest : a ∈ bs := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simp [h] : ¬ (b == a) = true)]
      simp only [weightSum]
      rw [ih hrest]
      omega

theorem weighted_subset (weight : Nat → Nat) (xs ys : List Nat) (h : xs.Nodup)
    (sub : xs ⊆ ys) : weightSum weight xs ≤ weightSum weight ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have split := List.nodup_cons.mp h
    have first := sub (List.mem_cons_self (a:=a) (l:=as))
    have rest : as ⊆ ys.erase a := by
      intro x hx
      have distinct : x ≠ a := fun eq => split.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne distinct).2 (sub (List.mem_cons_of_mem _ hx))
    change weight a + weightSum weight as ≤ weightSum weight ys
    rw [erase_weight weight a ys first]
    exact Nat.add_le_add_left (ih _ split.2 rest) _

theorem label_nodup (f : Nat → Nat) (xs : List Nat) (h : xs.Nodup)
    (exclusive : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,rest⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro label
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp label
      have he := exclusive x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) eq
      exact ha (he ▸ hx)
    · exact ih rest (fun x hx y hy => exclusive x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy))

theorem sum_edges (weight parent : Nat → Nat) (l : Nat) (xs : List Nat)
    (edge : ∀ q ∈ xs, (2*l-1)*weight q ≤ l*weight (parent q)) :
    (2*l-1)*weightSum weight xs ≤ l*weightSum weight (xs.map parent) := by
  induction xs with
  | nil => simp [weightSum]
  | cons a as ih =>
    have current := edge a (List.mem_cons_self ..)
    have rest := ih (fun q hq => edge q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons,weightSum,Nat.mul_add] using
      Nat.add_le_add current rest

theorem split_weight (weight : Nat → Nat) (attached : Nat → Bool) (xs : List Nat) :
    weightSum weight (xs.filter attached) + weightSum weight (xs.filter (fun x => !attached x))
      = weightSum weight xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : attached a <;> simp [h,weightSum] <;> omega

/-- Under a score proportional to the reciprocal, the complete internal forest is
paid by its exterior root mass.  An ambient unit can be any positive common multiple. -/
theorem forest_charge (nodes : List Nat) (weight parent : Nat → Nat) (attached : Nat → Bool)
    (l units : Nat) (hl : 0 < l) (uniqueNodes : nodes.Nodup)
    (floor : ∀ p ∈ nodes, l ≤ p) (common : ∀ p ∈ nodes, p*weight p=units)
    (parentIn : ∀ q ∈ nodes, attached q = true → parent q ∈ nodes)
    (geometry : ∀ q ∈ nodes, attached q = true → 2*parent q ≤ q+1)
    (exclusive : ∀ x ∈ nodes, ∀ y ∈ nodes, attached x = true → attached y = true →
      parent x = parent y → x=y) :
    (l-1)*weightSum weight nodes ≤ (2*l-1)*weightSum weight (nodes.filter (fun q => !attached q)) := by
  let internal := nodes.filter attached
  have proj (q : Nat) (hq : q ∈ internal) : q ∈ nodes ∧ attached q = true := List.mem_filter.mp hq
  have hr (q : Nat) (hq : q ∈ internal) : parent q ∈ nodes := parentIn q (proj q hq).1 (proj q hq).2
  have dup := label_nodup parent internal (uniqueNodes.filter _) (fun x hx y hy =>
      exclusive x (proj x hx).1 y (proj y hy).1 (proj x hx).2 (proj y hy).2)
  have sub : internal.map parent ⊆ nodes := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact hr q hq
  have hbound := sum_edges weight parent l internal (fun q hq =>
    edge_bound hl (floor _ (hr q hq))
      (geometry q (proj q hq).1 (proj q hq).2)
      ((common _ (hr q hq)).trans (common q (proj q hq).1).symm))
  have hpaid := Nat.le_trans hbound (Nat.mul_le_mul_left l (weighted_subset weight _ _ dup sub))
  let r := weightSum weight (nodes.filter (fun q => !attached q))
  let t := weightSum weight nodes
  let i := weightSum weight internal
  have sum : i+r=t := split_weight weight attached nodes
  change (2*l-1)*i ≤ l*t at hpaid
  change (l-1)*t ≤ (2*l-1)*r
  have scale : (2*l-1) = (l-1)+l := by omega
  have full : (2*l-1)*t = (2*l-1)*i + (2*l-1)*r := by rw [←sum,Nat.mul_add]
  have expand : (2*l-1)*t = (l-1)*t+l*t := by rw [scale,Nat.add_mul]
  rw [expand] at full
  omega

#print axioms weighted_subset
#print axioms label_nodup
#print axioms forest_charge

def sharedDen : List Nat → Nat
  | [] => 1
  | p::ps => p*sharedDen ps

private theorem member_dvd_den (nodes : List Nat) (p : Nat) (hp : p ∈ nodes) : p ∣ sharedDen nodes := by
  induction nodes with
  | nil => simp at hp
  | cons a as ih =>
    change p ∣ a * sharedDen as
    rcases List.mem_cons.mp hp with eq | rest
    · subst a
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih rest) (Nat.dvd_mul_left ..)

def chosen (nodes : List Nat) (q : Nat) : Option Nat :=
  nodes.find? (fun p => (q+1)%p == 0)

private theorem chosen_details {nodes : List Nat} {q : Nat} (attached : (chosen nodes q).isSome=true) :
    (chosen nodes q).getD 0 ∈ nodes ∧ (chosen nodes q).getD 0 ∣ q+1 := by
  obtain eq | ⟨p,eq⟩ := Option.eq_none_or_eq_some (chosen nodes q)
  · simp [eq] at attached
  · have prop := List.find?_some (p:=(fun p : Nat => (q+1)%p == 0)) (l:=nodes) eq
    refine ⟨by simpa [eq] using List.mem_of_find?_eq_some eq,?_⟩
    simpa [eq] using Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp prop)

private theorem odd_edge {p q : Nat} (hp : p%2=1) (hq : q%2=1) (div : p∣q+1) :
    2*p ≤ q+1 := by
  obtain ⟨m,hm⟩ := div
  have hmpos : m≠0 := by intro e; simp [e] at hm
  have h1 : m≠1 := by
    intro e
    rw [e,Nat.mul_one] at hm
    omega
  have low : 2≤m := by omega
  calc 2*p = p*2 := Nat.mul_comm _ _
       _ ≤ p*m := Nat.mul_le_mul_left _ low
       _ = q+1 := hm.symm

theorem roots_iff (nodes : List Nat) (q : Nat) :
    (chosen nodes q).isNone=true ↔ ∀ p ∈ nodes, ¬ p∣q+1 := by
  rw [Option.isNone_iff_eq_none, chosen, List.find?_eq_none]
  simp only [beq_iff_eq, Nat.dvd_iff_mod_eq_zero]

/-- For any list of distinct odd divisors and its full actual divisibility graph,
only the uniqueness of each supplier is assumed. The common units, reciprocal
weights, predecessors, attached vertices and terminal partition are computed. -/
theorem charge_by_divisors (nodes : List Nat) (l : Nat) (hl : 0<l)
    (hn : nodes.Nodup) (floor : ∀ p ∈ nodes, l≤p) (odd : ∀ p ∈ nodes, p%2=1)
    (exclusive : ∀ x ∈ nodes, ∀ y ∈ nodes, ∀ p ∈ nodes, p∣x+1 → p∣y+1 → x=y) :
    (l-1)*weightSum (fun p => sharedDen nodes/p) nodes ≤
    (2*l-1)*weightSum (fun p => sharedDen nodes/p) (nodes.filter (fun q => !(chosen nodes q).isSome)) := by
  let parent := fun q => (chosen nodes q).getD 0
  let attached := fun q => (chosen nodes q).isSome
  apply forest_charge nodes _ parent attached l (sharedDen nodes) hl hn floor
  · intro p hp
    exact Nat.mul_div_cancel' (member_dvd_den nodes p hp)
  · intro q _ hq
    exact (chosen_details hq).1
  · intro q hq h
    obtain ⟨hp,hd⟩ := chosen_details h
    exact odd_edge (odd _ hp) (odd q hq) hd
  · intro x hx y hy ax ay eq
    obtain ⟨px,dx⟩ := chosen_details ax
    have dy := (chosen_details ay).2
    change (chosen nodes x).getD 0 = (chosen nodes y).getD 0 at eq
    exact exclusive x hx y hy _ px dx (eq ▸ dy)

#print axioms roots_iff
#print axioms charge_by_divisors

end E1052ForestCharge
