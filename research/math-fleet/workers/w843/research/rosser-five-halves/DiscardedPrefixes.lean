import FirstDiscard

namespace Fleet687.Rosser

variable {ι : Type*}

/-- The selected prefix and the exact unprocessed suffix at its first cut. -/
abbrev Cut (ι : Type*) := List ι × List ι

def cuts (stop : Bool) (gate : Gate) (charge : ι → Nat) :
    List ι → Bool → Nat → List (Cut ι)
  | [], _, _ => []
  | p :: rest, parity, cost =>
      cuts stop gate charge rest parity cost ++
        (if !parity == stop && gate (cost+charge p) (charge p) then [([p],rest)]
         else (cuts stop gate charge rest (!parity) (cost+charge p)).map
           (fun t => (p :: t.1, t.2)))

def prefixProduct (v : ι → ℝ) : List ι → ℝ
  | [] => 1
  | p :: rest => v p * prefixProduct v rest

def cutMass (v : ι → ℝ) : List (Cut ι) → ℝ
  | [] => 0
  | t :: rest => prefixProduct v t.1 * remaining v t.2 + cutMass v rest

private theorem cut_append (v : ι → ℝ) (xs ys : List (Cut ι)) :
    cutMass v (xs++ys) = cutMass v xs + cutMass v ys := by
  induction xs with
  | nil => simp [cutMass]
  | cons t ts ih => simp [cutMass,ih,add_assoc]

private theorem cut_extend (v : ι → ℝ) (p : ι) (xs : List (Cut ι)) :
    cutMass v (xs.map (fun t => (p :: t.1,t.2))) = v p*cutMass v xs := by
  induction xs with
  | nil => simp [cutMass]
  | cons t ts ih =>
    simp only [List.map_cons,cutMass,prefixProduct,ih]
    ring

theorem boundary_eq_cuts (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (v : ι → ℝ) (ps : List ι) (parity : Bool) (cost : Nat) :
    boundary stop gate charge v ps parity cost = cutMass v (cuts stop gate charge ps parity cost) := by
  induction ps generalizing parity cost with
  | nil => rfl
  | cons p rest ih =>
    simp only [boundary,cuts,cut_append,ih]
    split <;> simp [cutMass,prefixProduct,cut_extend]

theorem cut_has_front (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (ps : List ι) (parity : Bool) (cost : Nat) {t : Cut ι}
    (member : t ∈ cuts stop gate charge ps parity cost) :
    ∃ front : List ι, ps=front++t.2 ∧ t.1 ≠ [] := by
  induction ps generalizing parity cost t with
  | nil => simp [cuts] at member
  | cons p rest ih =>
    rw [cuts,List.mem_append] at member
    rcases member with skipped | taken
    · obtain ⟨front,eq,nz⟩ := ih parity cost skipped
      exact ⟨p::front,congrArg (p :: ·) eq,nz⟩
    · by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · have same : t = ([p],rest) := by simpa [cut] using taken
        subst t
        exact ⟨[p],rfl,by simp⟩
      · simp only [if_neg cut,List.mem_map] at taken
        obtain ⟨old,member,rfl⟩ := taken
        obtain ⟨front,eq,_⟩ := ih (!parity) (cost+charge p) member
        exact ⟨p::front,congrArg (p :: ·) eq,by simp⟩

end Fleet687.Rosser

#print axioms Fleet687.Rosser.boundary_eq_cuts
#print axioms Fleet687.Rosser.cut_has_front
