import Init

namespace AdjacentMoments.RunMasks

def run (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s :: run (s+1) n

def image (s : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [s,s+1]
  | n+2 => s :: (run (s+2) n ++ [s+n+3])

def mask (xs : List Nat) := (xs.map (fun e => 2^e)).sum

@[simp] theorem mask_nil : mask [] = 0 := rfl
@[simp] theorem mask_cons (s : Nat) (xs : List Nat) :
    mask (s::xs) = 2^s+mask xs := rfl
@[simp] theorem mask_append (xs ys : List Nat) : mask (xs++ys) = mask xs+mask ys := by
  simp [mask,List.sum_append]

theorem mask_interval (s n : Nat) : mask (run s n) + 2^s = 2^(s+n) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    have h := ih (s+1)
    rw [show s+1+n=s+(n+1) by omega, Nat.pow_succ 2 s] at h
    rw [run, mask_cons]
    omega

theorem triple_mask (s n : Nat) : mask (image s n) = 3*mask (run s n) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simp [image,run,Nat.pow_succ]; omega
    | succ n =>
      have h := mask_interval (s+2) n
      rw [show s+2+n=s+n+2 by omega] at h
      have hs : 2^(s+2)=4*2^s := by rw [Nat.pow_succ,Nat.pow_succ];omega
      rw [hs] at h
      have he : 2^(s+n+3)=2*2^(s+n+2) := by rw [Nat.pow_succ];omega
      simp only [image,run,mask_cons,mask_append,mask_nil,Nat.add_zero]
      rw [show s+1+1=s+2 by omega,he,Nat.pow_succ 2 s]
      omega

@[simp] theorem run_length (s n : Nat) : (run s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem image_factors (s n : Nat) :
    n ≤ (image s n).length ∧ (run s n).sum+n ≤ (image s n).sum := by
  cases n with
  | zero => simp [image,run]
  | succ n =>
    cases n with
    | zero => simp [run,image]
    | succ n =>
      simp [run,image,List.sum_append, show s+1+1=s+2 by omega]
      omega

def source (rs : List (Nat × Nat)) := rs.flatMap (fun p => run p.1 p.2)
def expanded (rs : List (Nat × Nat)) := rs.flatMap (fun p => image p.1 p.2)

theorem all_runs (rs : List (Nat × Nat)) :
    mask (expanded rs)=3*mask (source rs) ∧
    (source rs).length ≤ (expanded rs).length ∧
    (source rs).sum+(source rs).length ≤ (expanded rs).sum := by
  induction rs with
  | nil => decide
  | cons r t ih =>
    obtain ⟨s,n⟩ := r
    obtain ⟨im,ic,ie⟩ := ih
    obtain ⟨hc,he⟩ := image_factors s n
    have hm := triple_mask s n
    simp only [expanded,source,List.flatMap_cons,mask_append,List.length_append,List.sum_append] at *
    simp only [run_length] at *
    omega

#print axioms all_runs
end AdjacentMoments.RunMasks
