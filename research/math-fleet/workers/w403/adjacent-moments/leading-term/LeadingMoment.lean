import Init

namespace LeadingMoment

def elementary : List Nat → Nat → Nat
  | [], 0 => 1
  | [], _+1 => 0
  | _::xs, 0 => elementary xs 0
  | x::xs, k+1 => elementary xs (k+1) + x * elementary xs k

theorem constant (xs : List Nat) : elementary xs 0=1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem past (xs : List Nat) (k : Nat) (h : xs.length<k) : elementary xs k=0 := by
  induction xs generalizing k with
  | nil => cases k with | zero => simp at h | succ k => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have hk : xs.length<k := by simp at h;omega
      simp [elementary,ih k hk,ih (k+1) (by omega)]

theorem top (xs : List Nat) : elementary xs xs.length=xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [elementary,past xs (xs.length+1) (by omega),ih]

theorem adjacent (M : Nat) (xs : List Nat) (bound : ∀ a ∈ xs, M≤a) (k : Nat)
    (room : k<xs.length) : M*elementary xs k ≤ (k+1)*elementary xs (k+1) := by
  induction xs generalizing k with
  | nil => simp at room
  | cons x xs ih =>
    have hx := bound x (by simp)
    have tail : ∀ a ∈ xs,M≤a := fun a h => bound a (List.mem_cons_of_mem _ h)
    cases k with
    | zero =>
      simp [constant,elementary]
      omega
    | succ k =>
      have prev := ih tail k (by simp at room;omega)
      have first := Nat.mul_le_mul_right (elementary xs (k+1)) hx
      have second := Nat.mul_le_mul_left x prev
      have pair := Nat.add_le_add first second
      calc
        M*elementary (x::xs) (k+1) ≤ (k+1+1)*(x*elementary xs (k+1)) := by
          simpa only [elementary,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
            Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using pair
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

def rising (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rising d k * (d+k)

def term (d : Nat) (xs : List Nat) (k : Nat) := rising d k * elementary xs k

theorem nextTerm (d M : Nat) (hd : 0<d) (xs : List Nat) (h : ∀ a ∈ xs,M≤a) (k : Nat)
    (hk : k<xs.length) : M*term d xs k ≤ term d xs (k+1) := by
  have a := adjacent M xs h k hk
  have b := Nat.mul_le_mul_right (elementary xs (k+1)) (show k+1≤d+k by omega)
  have c := Nat.mul_le_mul_left (rising d k) (Nat.le_trans a b)
  simpa only [term,rising,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using c

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => prefixSum f k + f (k+1)

theorem geometric (f : Nat → Nat) (M : Nat) (hM : 0<M) (h0 : 0<f 0) (s : Nat)
    (h : ∀ k,s>k → M*f k ≤ f (k+1)) : (M-1)*prefixSum f s < M*f s := by
  induction s with
  | zero => exact (Nat.mul_lt_mul_right h0).2 (by omega)
  | succ s ih =>
    have e := ih (fun k hk => h k (by omega))
    have step := h s (by omega)
    have strict := Nat.add_lt_add_right (Nat.lt_of_lt_of_le e step) ((M-1)*f (s+1))
    have eq : f (s+1)+(M-1)*f (s+1)=M*f (s+1) := by
      have eq := Nat.add_mul 1 (M-1) (f (s+1))
      rw [Nat.one_mul,show 1+(M-1)=M by omega] at eq
      exact eq.symm
    rw [eq] at strict
    simpa only [prefixSum,Nat.mul_add] using strict

theorem leadingBound (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
    (h : ∀ a ∈ xs,M≤a) :
    (M-1)*prefixSum (term d xs) xs.length < M*(rising d xs.length * xs.prod) := by
  have g := geometric (term d xs) M hM (by simp [term,rising,constant]) xs.length (nextTerm d M hd xs h)
  simpa only [term,top] using g

theorem rising_shift (d k : Nat) : rising d (k+1) = d*rising (d+1) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    change rising d (k+1)*(d+(k+1))=d*(rising (d+1) k*(d+1+k))
    rw [ih,show d+(k+1)=d+1+k by omega,Nat.mul_assoc]

theorem insertTerm (d x k : Nat) (xs : List Nat) : term d (x::xs) (k+1) =
    term d xs (k+1) + (d*x)*term (d+1) xs k := by
  unfold term
  rw [elementary,Nat.mul_add,rising_shift]
  ac_rfl

theorem insertPrefix (d x : Nat) (xs : List Nat) (n : Nat) :
    prefixSum (term d (x::xs)) (n+1) = prefixSum (term d xs) (n+1) +
      (d*x)*prefixSum (term (d+1) xs) n := by
  induction n with
  | zero =>
    change term d (x::xs) 0 + term d (x::xs) (0+1) =
      (term d xs 0 + term d xs (0+1)) + d*x*term (d+1) xs 0
    rw [insertTerm]
    simp only [term,rising,constant,Nat.mul_one,Nat.add_assoc]
  | succ n ih =>
    change prefixSum (term d (x::xs)) (n+1) + term d (x::xs) (n+1+1) = _
    rw [ih,insertTerm]
    simp only [prefixSum,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- Each element is omitted or included, with the ascending factorial accounting
for its possible positions among the chosen elements. -/
def moment (d : Nat) : List Nat → Nat
  | [] => 1
  | x::xs => moment d xs + d*x*moment (d+1) xs

theorem moment_eq (xs : List Nat) (d : Nat) :
    moment d xs = prefixSum (term d xs) xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [moment,ih d,ih (d+1)]
    rw [List.length_cons,insertPrefix]
    simp only [prefixSum,term,past xs (xs.length+1) (by omega),Nat.mul_zero,Nat.add_zero]

theorem twoSided (d M : Nat) (hd : 0<d) (hM : 0<M) (xs : List Nat)
    (h : ∀ a ∈ xs,M≤a) :
    rising d xs.length * xs.prod ≤ moment d xs ∧
    (M-1)*moment d xs < M*(rising d xs.length * xs.prod) := by
  rw [moment_eq]
  constructor
  · have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_add_left _ _
    simpa only [term,top] using bound (term d xs) xs.length
  · exact leadingBound d M hd hM xs h

theorem onlyInteger (M N z : Nat) (hM : N<M) (hN : 0<N)
    (lower : (M-1)*N < M*z) (upper : (M-1)*z < M*N) : z=N := by
  by_cases h : z<N
  · have b := Nat.mul_le_mul_left M (show z≤N-1 by omega)
    rw [Nat.mul_sub,Nat.mul_one] at b
    rw [Nat.sub_mul,Nat.one_mul] at lower
    omega
  · by_cases g : z=N
    · exact g
    · have b := Nat.mul_le_mul_left (M-1) (show N+1≤z by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul] at b
      omega

/-- Only a power-of-two factorial ratio can permit an equality above the bound. -/
theorem dyadicRatio (M N d u v : Nat) (hN : 2≤N) (hm : N<M) (sum : Nat)
    (lo1 : d*2^u≤sum) (lo2 : d*(N*2^v)≤sum)
    (hi1 : (M-1)*sum < M*(d*2^u)) (hi2 : (M-1)*sum < M*(d*(N*2^v))) :
    ∃ e : Nat, N=2^e := by
  have left := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (M-1) lo2) hi1
  have right := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (M-1) lo1) hi2
  have cancel (a b c l r : Nat) (h : a*(c*l)<b*(c*r)) : a*l<b*r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=c)
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have L := cancel _ _ _ _ _ left
  have U := cancel _ _ _ _ _ right
  have mn : M ≤ (M-1)*N := by
    have w := Nat.mul_le_mul_left (M-1) hN
    rw [show (M-1)*2=(M-1)+(M-1) by omega] at w
    omega
  have uv : v≤u := by
    by_cases h : v≤u
    · exact h
    · have powle := Nat.pow_le_pow_right (n:=2) (by decide) (show u≤v by omega)
      have le := Nat.mul_le_mul mn powle
      rw [Nat.mul_assoc] at le
      omega
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le uv
  have eL : (M-1)*N<M*2^e := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^v)
    rw [he,Nat.pow_add] at L
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using L
  have eU : (M-1)*2^e<M*N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^v)
    rw [he,Nat.pow_add] at U
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using U
  exact ⟨e,(onlyInteger M N (2^e) hm (by omega) eL eU).symm⟩

#print axioms twoSided
#print axioms dyadicRatio
end LeadingMoment
