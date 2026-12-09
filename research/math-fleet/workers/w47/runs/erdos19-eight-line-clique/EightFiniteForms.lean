import SevenEnumerate

namespace Erdos19.EightSearch

private def distinctAux : List Nat → List Nat → List Nat
  | [],_ => []
  | x::xs,seen =>
    if x∈seen then distinctAux xs seen else x::distinctAux xs (x::seen)

/-- Distinct occupied point types occur in first-occurrence order. -/
def oldTypes (before : List Nat) := distinctAux before []

private theorem mem_distinctAux (m : Nat) (xs seen : List Nat) :
    m∈distinctAux xs seen ↔ m∈xs ∧ m∉seen := by
  induction xs generalizing seen with
  | nil => simp [distinctAux]
  | cons x xs ih =>
    by_cases used : x∈seen <;> by_cases equal : m=x <;> simp_all [distinctAux,List.mem_cons]

private theorem nodup_distinctAux (xs seen : List Nat) : (distinctAux xs seen).Nodup := by
  induction xs generalizing seen with
  | nil => simp [distinctAux]
  | cons x xs ih =>
    by_cases used : x∈seen <;> simp [distinctAux,used,ih,mem_distinctAux]

theorem mem_oldTypes {m : Nat} {xs : List Nat} : m∈oldTypes xs ↔ m∈xs := by
  simp [oldTypes,mem_distinctAux]

theorem nodup_oldTypes (xs : List Nat) : (oldTypes xs).Nodup := nodup_distinctAux xs []

def markFirst (bit sig : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if x=sig then (sig+bit)::xs else x::markFirst bit sig xs

def appendLine (bit : Nat) (last : Bool) (before : List Nat) (spent : Nat) :
    List (List Nat × Nat) :=
  (List.range 6).flatMap fun n =>
    (E19Seven.siteChoices (oldTypes before) 0 n).flatMap fun selected =>
      (List.range (6-n)).filterMap fun fresh =>
        let total := spent+E19Seven.cost (n+fresh)
        if 3≤n+fresh ∧ before.length+fresh≤13 ∧
            total+(if last then 0 else 2)≤23 ∧ (last=false ∨ before.length+fresh=13) then
          some (selected.foldl (fun xs m => markFirst bit m xs) before ++
            List.replicate fresh bit,total)
        else none

def eightForms (core counts : List Nat) : List (List Nat) :=
  let base:=E19Seven.baseSites core counts
  let spent:=E19Seven.spentCost core counts
  (appendLine 64 false base spent).flatMap fun s => (appendLine 128 true s.1 s.2).map Prod.fst

def unpackOrder (tag : Nat) : List Nat :=
  (List.range 8).map fun i => ((tag / 256) >>> (3*i)) % 8

def columnAt (ordered : List Nat) (p : Nat) : Nat :=
  ((List.range 8).map fun i => if ordered[i]!.testBit p then 2^i else 0).sum

def modelColumns (masks order : List Nat) : List Nat :=
  let relabelled:=order.map fun j => masks[j]!
  (List.range 13).map (columnAt relabelled)

def sortColumns (cols : List Nat) := cols.mergeSort (· ≤ ·)

def witnessOK (models : Array (List Nat)) (form : List Nat) (tag : Nat) : Bool :=
  match models[tag%256]? with
  | none => false
  | some masks =>
    let order:=unpackOrder tag
    decide (order.Perm (List.range 8)) &&
      (sortColumns (modelColumns masks order) == sortColumns form)

def witnessed (models : Array (List Nat)) : List (List Nat) → List Nat → Bool
  | [],[] => true
  | form::rest,tag::tail => witnessOK models form tag && witnessed models rest tail
  | _,_ => false

theorem witness_sound {models : Array (List Nat)} {form : List Nat} {tag : Nat}
    (pass : witnessOK models form tag=true) :
    ∃ masks order, models[tag%256]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  cases h : models[tag%256]? with
  | none => simp [witnessOK,h] at pass
  | some masks =>
    have ok : (unpackOrder tag).Perm (List.range 8) ∧
        sortColumns (modelColumns masks (unpackOrder tag))=sortColumns form := by
      simpa only [witnessOK,h,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using pass
    refine ⟨masks,unpackOrder tag,(by first | exact h | rfl),ok.1,?_⟩
    have left := (List.mergeSort_perm (modelColumns masks (unpackOrder tag)) (· ≤ ·)).symm
    have right := List.mergeSort_perm form (· ≤ ·)
    change (modelColumns masks (unpackOrder tag)).Perm (sortColumns (modelColumns masks (unpackOrder tag))) at left
    rw [ok.2] at left
    exact left.trans right

theorem all_witnesses_sound (models : Array (List Nat)) (forms : List (List Nat)) (tags : List Nat)
    (pass : witnessed models forms tags=true) :
    ∀ form∈forms, ∃ tag∈tags, witnessOK models form tag=true := by
  induction forms generalizing tags with
  | nil => simp
  | cons f fs ih =>
    cases tags with
    | nil => simp [witnessed] at pass
    | cons t ts =>
      obtain ⟨hf,ht⟩:=Bool.and_eq_true_iff.mp pass
      intro form member
      rcases List.mem_cons.mp member with eq|inTail
      · subst form
        exact ⟨t,by simp,hf⟩
      · obtain ⟨a,ha,ok⟩:=ih ts ht form inTail
        exact ⟨a,List.mem_cons_of_mem _ ha,ok⟩

#print axioms witness_sound
#print axioms all_witnesses_sound
end Erdos19.EightSearch
