import SevenEnumerate

namespace E19Seven

def singles : List Nat := [1,2,4,8,16,32]
def multiplicities (privateSites : List Nat) :=
  [privateSites.count 1, privateSites.count 2, privateSites.count 4,
   privateSites.count 8, privateSites.count 16, privateSites.count 32]

private theorem nonempty_signature : ∀ m : Fin 64,
    m.val≠0 → m.val∉highSites → m.val∈singles := by decide +kernel

theorem partition_filter (xs : List Nat) (f : Nat → Bool) :
    xs.Perm ((xs.filter f)++(xs.filter fun a=>!(f a))) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases val : f a with
    | true => simpa [val] using ih.cons a
    | false => simpa [val] using (ih.cons a).trans List.perm_middle.symm

private theorem histogram_count (keys xs : List Nat) (v : Nat) :
    (keys.flatMap fun k => List.replicate (xs.count k) k).count v =
    keys.count v * xs.count v := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    by_cases same : k=v
    · subst k
      simp [ih,List.count_cons,Nat.add_mul,Nat.add_comm]
    · simp [ih,List.count_cons,List.count_replicate,same]

theorem histogram_complete (keys xs : List Nat) (nodup : keys.Nodup)
    (recorded : ∀ k∈xs,k∈keys) :
    (keys.flatMap fun k => List.replicate (xs.count k) k).Perm xs := by
  apply List.perm_iff_count.mpr
  intro k
  rw [histogram_count,nodup.count]
  by_cases h : k∈keys
  · simp [h]
  · have absent : k∉xs := fun hx => h (recorded k hx)
    simp [h,List.count_eq_zero.mpr absent]

theorem private_buckets (core low : List Nat) :
    baseSites core (multiplicities low) =
    core++(singles.flatMap fun k => List.replicate (low.count k) k) := rfl

/-- Every nonzero six-bit point column is either an intersection represented
once in the core, or belongs to one of the six private-point buckets. -/
theorem base_recovers (actual core : List Nat)
    (bounded : ∀ x∈actual, x≠0 ∧ x<64)
    (coversHigh : core.Perm (actual.filter (fun x=>decide (x∈highSites)))) :
    let low := actual.filter (fun x=>!(decide (x∈highSites)))
    (baseSites core (multiplicities low)).Perm actual := by
  let f := fun x : Nat => decide (x∈highSites)
  let low := actual.filter fun x => !(f x)
  change (baseSites core (multiplicities low)).Perm actual
  rw [private_buckets]
  apply (coversHigh.append (histogram_complete singles low (by decide +kernel) ?_)).trans
  · exact (partition_filter actual f).symm
  · intro k hk
    obtain ⟨mem,out⟩ := List.mem_filter.mp hk
    obtain ⟨ne,lt⟩ := bounded k mem
    exact nonempty_signature ⟨k,lt⟩ ne (by simpa [f] using out)

end E19Seven
#print axioms E19Seven.base_recovers
