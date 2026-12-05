import Rule30MaskedDeadline

/-! # Visible loops in every finite eastern strip under a proposed periodic center

The graph uses only edges actually visited after the chosen onset. At aligned
returns to a recurrent strip state, two physical segments can be traversed
in either order. Finite western separation makes the resulting equal-length
masked words distinct. The spliced walks need only obey the strip dynamics.
-/

namespace W51.MixedClock.Recurrent

/-- A walk assembled from time steps of the recorded trajectory.
The edge at index t carries observation obs t. -/
inductive Walk {S B : Type*} (state : ℕ → S) (obs : ℕ → B) : S → List B → S → Prop
  | nil (v : S) : Walk state obs v [] v
  | cons (t : ℕ) {word : List B} {v : S}
      (tail : Walk state obs (state (t+1)) word v) :
      Walk state obs (state t) (obs t :: word) v

theorem Walk.join {S B : Type*} {state : ℕ → S} {obs : ℕ → B} {x y z : S} {a b : List B}
    (first : Walk state obs x a y) (second : Walk state obs y b z) :
    Walk state obs x (a++b) z := by
  induction first with
  | nil => exact second
  | cons t prev ih => apply Walk.cons; solve_by_elim

/-- The graph vertex is the clock phase and the first d cells east of the center. -/
def vertex (N p d t : ℕ) : ℕ × (Fin d → Bool) :=
  (t % p, fun j => Rule30.state (N+t) ((j.val+1 : ℕ) : ℤ))

def masked (N t : ℕ) : Bool := Rule30.centerColumn (N+t) || Rule30.state (N+t) 1

private def segment {B : Type*} (obs : ℕ → B) (t n : ℕ) : List B :=
  match n with
  | 0 => []
  | n+1 => obs t :: segment obs (t+1) n

private theorem seg_length {B : Type*} (obs : ℕ → B) (t n : ℕ) : (segment obs t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [segment, ih]

private theorem seg_read {B : Type*} (obs : ℕ → B) (t n k : ℕ) (hk : k < n) :
    (segment obs t n)[k]? = some (obs (t+k)) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [segment]
    | succ k =>
      have h := ih (t+1) k (by omega)
      simpa only [segment, List.getElem?_cons_succ,
        show t + (k+1) = t+1+k by omega] using h

private theorem append_read {B : Type*} (a b : List B) (k : ℕ) (hk : k < a.length) :
    (a++b)[k]? = a[k]? := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (xs++b)[k]? = xs[k]?
      apply ih
      simpa using hk

private theorem seg_join {B : Type*} (obs : ℕ → B) (t m n : ℕ) :
    segment obs t m ++ segment obs (t+m) n = segment obs t (m+n) := by
  induction m generalizing t with
  | zero => simp [segment]
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    change (obs t :: (segment obs (t+1) m ++ segment obs (t+(m+1)) n)) =
      obs t :: segment obs (t+1) (m+n)
    rw [show t+(m+1) = t+1+m by omega, ih]

private theorem seg_walk {S B : Type*} (v : ℕ → S) (obs : ℕ → B) (t n : ℕ) :
    Walk v obs (v t) (segment obs t n) (v (t+n)) := by
  induction n generalizing t with
  | zero => exact .nil _
  | succ n ih =>
    rw [show t+(n+1) = t+1+n by omega]
    exact .cons t (ih (t+1))

private theorem always_hits {S : Type*} [Finite S] (f : ℕ → S) :
    ∃ v, ∀ bound : ℕ, ∃ t ≥ bound, f t = v := by
  classical
  obtain ⟨v, inf⟩ := Finite.exists_infinite_fiber f
  refine ⟨v, fun bound => ?_⟩
  have fi : Set.Infinite (f ⁻¹' {v}) := Set.infinite_coe_iff.mp inf
  have fr : ∃ᶠ t in Filter.atTop, t ∈ f ⁻¹' {v} := Nat.frequently_atTop_iff_infinite.mpr fi
  obtain ⟨t, ht, mem⟩ := Filter.frequently_atTop.mp fr bound
  exact ⟨t, ht, mem⟩

private theorem period_align (N p : ℕ)
    (per : ∀ t, N ≤ t → Rule30.centerColumn (t+p) = Rule30.centerColumn t) (i k : ℕ) :
    Rule30.centerColumn (N+p*i+k) = Rule30.centerColumn (N+k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, show N+(p*i+p)+k = (N+p*i+k)+p by omega]
    exact (per _ (by omega)).trans ih

/-- After any specified delay, the actual aligned trajectory in every finite eastern
strip supplies two positive closed segments with different masked words in opposite
orders. These yield two equal-duration loops from one vertex to itself. -/
theorem distinct_return_loops (N p d delay : ℕ) (hp : 0 < p)
    (per : ∀ t, N ≤ t → Rule30.centerColumn (t+p) = Rule30.centerColumn t) :
    ∃ t u v : ℕ, delay ≤ t ∧ t < u ∧ u < v ∧ vertex N p d t = vertex N p d u ∧
      vertex N p d u = vertex N p d v ∧
      ∃ a b : List Bool, Walk (vertex N p d) (masked N) (vertex N p d t) a (vertex N p d t) ∧
        Walk (vertex N p d) (masked N) (vertex N p d t) b (vertex N p d t) ∧
        a.length = v-t ∧ b.length = v-t ∧ a ≠ b := by
  classical
  let f (i : ℕ) : Fin d → Bool := (vertex N p d (p*i)).2
  obtain ⟨win, hits⟩ := always_hits f
  obtain ⟨i, hi, wi⟩ := hits delay
  obtain ⟨j, hj, wj⟩ := hits (i+1)
  let t := p*i
  let u := p*j
  have time_i : i ≤ t := Nat.le_mul_of_pos_left i hp
  have time_ij : t < u := Nat.mul_lt_mul_of_pos_left (by omega : i<j) hp
  obtain ⟨l, hl, wl⟩ := hits (N+2*u+1)
  let v := p*l
  have time_l : l ≤ v := Nat.le_mul_of_pos_left l hp
  have later : u < v := by omega
  have endpoints (a b : ℕ) (h : f a = f b) : vertex N p d (p*a) = vertex N p d (p*b) := by
    apply Prod.ext
    · simp [vertex]
    · exact h
  have tu : vertex N p d t = vertex N p d u := endpoints i j (wi.trans wj.symm)
  have uv : vertex N p d u = vertex N p d v := endpoints j l (wj.trans wl.symm)
  have aligned (k : ℕ) : Rule30.centerColumn (N+t+k) = Rule30.centerColumn (N+u+k) :=
    (period_align N p per i k).trans (period_align N p per j k).symm
  obtain ⟨k, hk, bad⟩ := masked_distinguishes_before (N+t) (N+u) (by omega) (fun k _ => aligned k)
  have hbad : masked N (t+k) ≠ masked N (u+k) := by
    simpa only [masked, Nat.add_assoc] using bad
  let A := segment (masked N) t (u-t)
  let B := segment (masked N) u (v-u)
  have aw := seg_walk (vertex N p d) (masked N) t (u-t)
  have bw := seg_walk (vertex N p d) (masked N) u (v-u)
  rw [show t+(u-t) = u by omega, ←tu] at aw
  rw [show u+(v-u) = v by omega, ←uv, ←tu] at bw
  refine ⟨t,u,v,by omega,time_ij,later,tu,uv,A++B,B++A,aw.join bw,bw.join aw,?_,?_,?_⟩
  · simp only [A, B, List.length_append, seg_length]; omega
  · simp only [A, B, List.length_append, seg_length]; omega
  · intro same
    have hA : A++B = segment (masked N) t ((u-t)+(v-u)) := by
      simpa only [show t+(u-t)=u by omega] using seg_join (masked N) t (u-t) (v-u)
    have short : k < B.length := by rw [seg_length]; omega
    have right := append_read B A k short
    rw [←same, hA, seg_read _ _ _ _ (by omega)] at right
    rw [show B[k]? = some (masked N (u+k)) from seg_read _ _ _ _ (by omega)] at right
    exact hbad (Option.some.inj right)

private def encode (a b : List Bool) : List Bool → List Bool
  | [] => []
  | x::xs => (if x then b else a) ++ encode a b xs

private theorem split_eq {α : Type*} (a b u v : List α) (len : a.length = b.length)
    (same : a++u = b++v) : a=b ∧ u=v := by
  induction a generalizing b with
  | nil =>
    have emp : b=[] := List.length_eq_zero_iff.mp len.symm
    subst b
    exact ⟨rfl,same⟩
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at same
      have rest := ih ys (by simpa using len) same.2
      exact ⟨by rw [same.1,rest.1], rest.2⟩

private theorem encode_unique (a b : List Bool) (len : a.length=b.length) (distinct : a≠b)
    (xs ys : List Bool) (hl : xs.length=ys.length) (he : encode a b xs = encode a b ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have elen : (if x then b else a).length = (if y then b else a).length := by
        cases x <;> cases y <;> simp_all
      have separate := split_eq _ _ _ _ elen he
      have heads : x=y := by
        cases x <;> cases y <;> simp_all
      rw [heads, ih ys (by simpa using hl) separate.2]

private theorem encode_len (a b : List Bool) (len : a.length=b.length) (bits : List Bool) :
    (encode a b bits).length = bits.length*a.length := by
  induction bits with
  | nil => simp [encode]
  | cons x xs ih => cases x <;> simp [encode, ih, ←len, Nat.succ_mul, Nat.add_comm]

private theorem encode_walk {S : Type*} {st : ℕ → S} {obs : ℕ → Bool} {s : S} {a b : List Bool}
    (wa : Walk st obs s a s) (wb : Walk st obs s b s) (bits : List Bool) :
    Walk st obs s (encode a b bits) s := by
  induction bits with
  | nil => exact Walk.nil _
  | cons x xs ih => cases x with
    | false => exact wa.join ih
    | true => exact wb.join ih

/-- Every finite width admits at least 2^n different length-nL masked words in
its graph of actually visited steps. Independently choosing return segments
gives the injection. The initial vertex and L are fixed for all n. -/
theorem exponential_words (N p d delay : ℕ) (hp : 0 < p)
    (per : ∀ t, N ≤ t → Rule30.centerColumn (t+p) = Rule30.centerColumn t) :
    ∃ t L : ℕ, delay ≤ t ∧ 0<L ∧ ∀ n : ℕ, ∃ code : (Fin n → Bool) → List Bool,
      Function.Injective code ∧ ∀ choice, (code choice).length = n*L ∧
        Walk (vertex N p d) (masked N) (vertex N p d t) (code choice) (vertex N p d t) := by
  obtain ⟨t,u,v,late,tu,uv,_,_,a,b,wa,wb,la,lb,distinct⟩ := distinct_return_loops N p d delay hp per
  have eqLen := la.trans lb.symm
  refine ⟨t,v-t,late,by omega,fun n => ⟨fun s => encode a b (List.ofFn s), ?_, ?_⟩⟩
  · intro x y h
    have same := encode_unique a b eqLen distinct (List.ofFn x) (List.ofFn y) (by simp) h
    exact List.ofFn_inj.mp same
  · intro choice
    exact ⟨by simp only [encode_len a b eqLen, List.length_ofFn, la], encode_walk wa wb _⟩

end W51.MixedClock.Recurrent
