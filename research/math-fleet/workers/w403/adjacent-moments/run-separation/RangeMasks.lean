import RunMasks
namespace AdjacentMoments.RunMasks

theorem mem_run (s n j : Nat) : j ∈ run s n ↔ s≤j ∧ j<s+n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => simp only [run,List.mem_cons,ih]; omega

theorem increasing_run (s n : Nat) : (run s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => exact .nil
  | succ n ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun j hj => ((mem_run _ _ _).mp hj).1, ih _⟩

theorem image_range (s n j : Nat) (h : j∈image s n) :
    0<n ∧ s≤j ∧ j<s+n+2 := by
  cases n with
  | zero => simp [image] at h
  | succ n =>
    cases n with
    | zero => simp [image] at h; omega
    | succ n =>
      simp only [image,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
      rw [mem_run] at h
      omega

theorem increasing_image (s n : Nat) : (image s n).Pairwise (· < ·) := by
  cases n with
  | zero => exact .nil
  | succ n =>
    cases n with
    | zero => simp [image]
    | succ n =>
      apply List.pairwise_cons.mpr
      constructor
      · intro j hj
        simp only [List.mem_append,List.mem_singleton] at hj
        rw [mem_run] at hj
        omega
      · apply List.pairwise_append.mpr
        refine ⟨increasing_run _ _,by simp,?_⟩
        intro i hi j hj
        obtain ⟨_,hu⟩ := (mem_run _ _ _).mp hi
        have : j=s+n+3 := by simpa using hj
        omega

def Separated (rs : List (Nat × Nat)) : Prop :=
  rs.Pairwise (fun p q => p.1+p.2+2≤q.1)

theorem build_increasing (rs : List (Nat × Nat)) (sep : Separated rs)
    (F : Nat → Nat → List Nat)
    (inc : ∀ s n, (F s n).Pairwise (· < ·))
    (bound : ∀ s n j, j∈F s n → s≤j ∧ j<s+n+2) :
    (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := by
  induction rs with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sep
    apply List.pairwise_append.mpr
    refine ⟨inc _ _,ih tail,?_⟩
    intro i hi j hj
    obtain ⟨q,hq,hj⟩ := List.mem_flatMap.mp hj
    have := first q hq
    have := (bound _ _ j hj).1
    have := (bound _ _ i hi).2
    omega

theorem source_sorted {rs} (sep : Separated rs) : (source rs).Pairwise (· < ·) := by
  exact build_increasing rs sep run increasing_run (fun s n j h => by
    obtain ⟨u,v⟩ := (mem_run _ _ _).mp h
    omega)

theorem expanded_sorted {rs} (sep : Separated rs) : (expanded rs).Pairwise (· < ·) := by
  exact build_increasing rs sep image increasing_image (fun _ _ _ h => (image_range _ _ _ h).2)

theorem expanded_within {rs : List (Nat × Nat)} {R : Nat} (hi : ∀ j∈source rs,j<2*R) :
    ∀ j∈expanded rs, j<2*R+2 := by
  intro j hj
  obtain ⟨⟨s,n⟩,hp,hj⟩ := List.mem_flatMap.mp hj
  obtain ⟨npos,_,ju⟩ := image_range s n j hj
  have hx : s+n-1∈source rs := by
    apply List.mem_flatMap.mpr
    exact ⟨(s,n),hp,(mem_run _ _ _).mpr (by omega)⟩
  have := hi _ hx
  omega
#print axioms expanded_sorted
#print axioms expanded_within
end AdjacentMoments.RunMasks
