module
public import ExponentialGap

@[expose] public section
namespace A154258.Gaps

variable {K : Type*} [Field K]

abbrev Terms (K : Type*) := List (K × K)

def eval (xs : Terms K) (n : Nat) : K := evalTerms xs Prod.fst Prod.snd n

def scaleTerms (u : K × K) (xs : Terms K) : Terms K :=
  xs.map (fun v => (u.1*v.1,u.2*v.2))

theorem eval_cons (u : K × K) (xs : Terms K) (n : Nat) :
    eval (u::xs) n = u.2 * u.1^n + eval xs n := evalTerms_cons _ _ _ _ _

theorem eval_scale (u : K × K) (xs : Terms K) (n : Nat) :
    eval (scaleTerms u xs) n = (u.2 * u.1^n) * eval xs n := by
  induction xs with
  | nil => simp [scaleTerms,eval,evalTerms]
  | cons v vs ih =>
    simp only [scaleTerms,List.map_cons,eval_cons,Prod.fst,Prod.snd,mul_pow] at *
    rw [ih]
    ring

theorem eval_append (xs ys : Terms K) (n : Nat) :
    eval (xs ++ ys) n = eval xs n + eval ys n := by
  simp [eval,evalTerms,List.map_append,List.sum_append]

def times (xs ys : Terms K) : Terms K := xs.flatMap (fun u => scaleTerms u ys)

theorem eval_times (xs ys : Terms K) (n : Nat) :
    eval (times xs ys) n = eval xs n * eval ys n := by
  induction xs with
  | nil => simp [times,eval,evalTerms]
  | cons u us ih =>
    change eval (scaleTerms u ys ++ times us ys) n = eval (u::us) n * eval ys n
    rw [eval_append,eval_scale,ih,eval_cons,add_mul]

theorem length_times (xs ys : Terms K) : (times xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [times]
  | cons u us ih =>
    change (scaleTerms u ys ++ times us ys).length = (us.length+1)*ys.length
    simp [scaleTerms,ih,Nat.add_mul,Nat.add_comm]

theorem units_times {xs ys : Terms K}
    (hx : ∀ u ∈ xs, u.1 ≠ 0) (hy : ∀ v ∈ ys, v.1 ≠ 0) :
    ∀ a ∈ times xs ys, a.1 ≠ 0 := by
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact mul_ne_zero (hx _ hu) (hy _ hv)

def expand : List (Terms K) → Terms K
  | [] => [(1,1)]
  | f::fs => times f (expand fs)

theorem expansion (fs : List (Terms K))
    (hsize : ∀ f ∈ fs, f.length ≤ 3)
    (hunits : ∀ f ∈ fs, ∀ u ∈ f, u.1 ≠ 0) :
    (expand fs).length ≤ 3^fs.length ∧
    (∀ u ∈ expand fs, u.1 ≠ 0) ∧
    ∀ n, eval (expand fs) n = (fs.map (fun f => eval f n)).prod := by
  induction fs with
  | nil => simp [expand,eval,evalTerms]
  | cons f fs ih =>
    obtain ⟨len,unit,values⟩ := ih
      (fun g hg => hsize g (List.mem_cons_of_mem _ hg))
      (fun g hg => hunits g (List.mem_cons_of_mem _ hg))
    refine ⟨?_,units_times (hunits f (by simp)) unit,?_⟩
    · rw [expand,length_times,List.length_cons,pow_succ,Nat.mul_comm (3^fs.length) 3]
      exact Nat.mul_le_mul (hsize f (by simp)) len
    · intro n
      simp only [expand,eval_times,values,List.map_cons,List.prod_cons]

/-- An actual nonzero product of k exponential polynomials with at most three
terms in each factor has a nonzero value in every interval of length 3^k. -/
theorem product_gap (fs : List (Terms K)) (hsize : ∀ f ∈ fs, f.length ≤ 3)
    (hunits : ∀ f ∈ fs, ∀ u ∈ f, u.1 ≠ 0)
    (seed : ∃ n, (fs.map (fun f => eval f n)).prod ≠ 0) (a : Nat) :
    ∃ i < 3^fs.length, (fs.map (fun f => eval f (a+i))).prod ≠ 0 := by
  obtain ⟨len,unit,values⟩ := expansion fs hsize hunits
  obtain ⟨n,h⟩ := seed
  have nz : ∃ n, eval (expand fs) n ≠ 0 := ⟨n,by rwa [values]⟩
  obtain ⟨i,hi,good⟩ := exponential_escape Prod.fst Prod.snd unit nz a
  exact ⟨i,lt_of_lt_of_le hi len,by rwa [← values (a+i)]⟩

end A154258.Gaps
#print axioms A154258.Gaps.product_gap
