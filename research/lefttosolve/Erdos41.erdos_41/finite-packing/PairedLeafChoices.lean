module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.PairedLeafChoices

/-- The marked upper site makes the two disjoint alternatives distinguishable. -/
structure Choice where
  lower : List Nat
  mark : Nat
  rest : List Nat

def upper (b : Choice) : List Nat := b.mark::b.rest

def allSites : List Choice → List Nat
  | [] => []
  | b::bs => b.lower ++ (upper b ++ allSites bs)

def pick : List Choice → List Bool → List Nat
  | b::bs, flag::flags => (if flag then upper b else b.lower) ++ pick bs flags
  | _,_ => []

def baseSum : List Choice → Nat
  | [] => 0
  | b::bs => b.lower.sum + baseSum bs

def ones : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + ones bs

theorem value (bs : List Choice) (flags : List Bool) (d : Nat)
    (len : flags.length=bs.length)
    (gap : ∀ b ∈ bs, (upper b).sum=b.lower.sum+d) :
    (pick bs flags).sum=baseSum bs + d*ones flags := by
  induction bs generalizing flags with
  | nil => cases flags <;> simp_all [pick,baseSum,ones]
  | cons b bs ih =>
    cases flags with
    | nil => simp at len
    | cons x xs =>
      have head := gap b (by simp)
      have tail := ih xs (by simp only [List.length_cons] at len; omega) (fun w hw => gap w (by simp [hw]))
      cases x <;> simp [pick,ones,baseSum,tail,head,Nat.mul_add] <;> omega

private theorem inside (bs : List Choice) (flags : List Bool) {x : Nat}
    (mem : x∈pick bs flags) : x∈allSites bs := by
  induction bs generalizing flags with
  | nil => simp [pick] at mem
  | cons b bs ih =>
    cases flags with
    | nil => simp [pick] at mem
    | cons flag flags =>
      rcases List.mem_append.mp mem with h | h
      · cases flag with
        | false => exact List.mem_append_left _ h
        | true => exact List.mem_append_right _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ (List.mem_append_right _ (ih flags h))

private theorem unmarked (b : Choice) (bs : List Choice) (flags : List Bool)
    (nd : (allSites (b::bs)).Nodup) : b.mark∉b.lower++pick bs flags := by
  obtain ⟨_,right,separate⟩ := List.nodup_append.mp nd
  obtain ⟨_,_,older⟩ := List.nodup_append.mp right
  have mark : b.mark∈upper b := List.mem_cons_self
  intro member
  rcases List.mem_append.mp member with lo | tail
  · exact separate _ lo _ (List.mem_append_left _ mark) rfl
  · exact older _ mark _ (inside bs flags tail) rfl

/-- Distinct choice masks give different multisets of actual sites, even
when the two masks have the same number of switches. -/
theorem injective (bs : List Choice) (x y : List Bool) (nd : (allSites bs).Nodup)
    (lx : x.length=bs.length) (ly : y.length=bs.length)
    (eq : (pick bs x).Perm (pick bs y)) : x=y := by
  induction bs generalizing x y with
  | nil => cases x <;> cases y <;> simp_all
  | cons b bs ih =>
    have tail := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
    cases x with
    | nil => simp at lx
    | cons i xs =>
      cases y with
      | nil => simp at ly
      | cons j ys =>
        have ax : xs.length=bs.length := by simp only [List.length_cons] at lx; omega
        have ay : ys.length=bs.length := by simp only [List.length_cons] at ly; omega
        have markX : b.mark∈upper b++pick bs xs := List.mem_append_left _ List.mem_cons_self
        have markY : b.mark∈upper b++pick bs ys := List.mem_append_left _ List.mem_cons_self
        cases i <;> cases j
        · exact congrArg (false :: ·) (ih xs ys tail ax ay ((List.perm_append_left_iff _).mp eq))
        · exact (unmarked b bs xs nd (eq.mem_iff.mpr markY)).elim
        · exact (unmarked b bs ys nd (eq.mem_iff.mp markX)).elim
        · exact congrArg (true :: ·) (ih xs ys tail ax ay ((List.perm_append_left_iff _).mp eq))

theorem same_slice (bs : List Choice) (x y : List Bool) (d : Nat)
    (lx : x.length=bs.length) (ly : y.length=bs.length) (weight : ones x=ones y)
    (gap : ∀ b ∈ bs, (upper b).sum=b.lower.sum+d) :
    (pick bs x).sum=(pick bs y).sum := by
  rw [value bs x d lx gap,value bs y d ly gap,weight]

end Erdos41.PairedLeafChoices
#print axioms Erdos41.PairedLeafChoices.value
#print axioms Erdos41.PairedLeafChoices.injective
#print axioms Erdos41.PairedLeafChoices.same_slice
