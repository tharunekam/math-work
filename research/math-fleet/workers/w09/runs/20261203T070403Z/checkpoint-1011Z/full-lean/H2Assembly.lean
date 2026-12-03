import RoundedMixture

namespace MO121687.Full
open Finset MvPolynomial

theorem profile_diag {σ : Type*} {n s : ℕ} (hn : 0<n) (hs : s<n) (u : Poly σ) :
    profile n s (List.replicate n u) = (n.choose s:Poly σ)*u^(2*n-2) := by
  let q := baseline n s
  let b := singletons n s
  have hbn : b<n := Nat.mod_lt _ hn
  have hsum : n*q+2*s+b = 2*n-2 := by
    have h : n*q+b=baseSlots n s := Nat.div_add_mod _ _
    dsimp [baseSlots] at h
    omega
  have hne : (n.choose b:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn.le).ne'
  have hc : C (1/(n.choose b:ℚ))*(n.choose b:Poly σ)=1 := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hne]
  simp only [profile,component,List.prod_replicate,List.map_replicate,elem_replicate]
  change C (1/(n.choose b:ℚ))*((u^n)^q*((n.choose s:Poly σ)*(u^2)^s)*
    ((n.choose b:Poly σ)*u^b)) = _
  rw [←hsum,pow_add,pow_add,pow_mul,pow_mul]
  calc
    _ = (C (1/(n.choose b:ℚ))*(n.choose b:Poly σ))*((n.choose s:Poly σ)*
      (((u^n)^q*(u^2)^s)*u^b)) := by ring
    _ = _ := by rw [hc,one_mul]

theorem mixture_diag {σ : Type*} {n : ℕ} (hn : 0<n) (u : Poly σ) :
    mixture n (List.replicate n u)=u^(2*n-2) := by
  rw [mixture,profile_diag hn hn]
  rw [sum_congr rfl (fun s hs => profile_diag hn (mem_range.mp hs) u)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [←sum_mul]
  have h : 1 + (∑ s∈range n,n.choose s) = 2^n := by
    have hh := Nat.sum_range_choose n
    rw [sum_range_succ,Nat.choose_self] at hh
    omega
  have h' : (1:Poly σ) + (∑ s∈range n,(n.choose s:Poly σ)) = (2:Poly σ)^n := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:Poly σ)) h
  have he (p z : Poly σ) : z+p*z=(1+p)*z := by ring
  rw [he,h',←mul_assoc,←map_ofNat C 2,←map_pow,←map_mul,←mul_pow]
  norm_num

private theorem aeval_elem {σ τ : Type*} (f : σ → Poly τ) (xs : List (Poly σ)) (s : ℕ) :
    aeval f (elem xs s) = elem (xs.map (aeval f)) s := by
  induction xs generalizing s with
  | nil => cases s <;> simp [elem]
  | cons x xs ih => cases s <;> simp [elem,ih]

theorem mixture_subst {σ τ : Type*} (f : σ → Poly τ) (n : ℕ) (xs : List (Poly σ)) :
    aeval f (mixture n xs) = mixture n (xs.map (aeval f)) := by
  have h (s : ℕ) : aeval f (profile n s xs) = profile n s (xs.map (aeval f)) := by
    simp [profile,component,map_list_prod,aeval_elem,List.map_map,Function.comp_def]
  simp [mixture,h]

noncomputable def shape3 {σ : Type*} (n : ℕ) (a b c : Poly σ) :=
  a::(a+b)::List.replicate (n-2) (a+b+c)

/-- A single three-variable coefficient comparison, sufficient for every
ordered terminal chain with two exceptional terms. -/
def Endpoint (n : ℕ) : Prop :=
  let xs := shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))
  Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^(2*n-2))

theorem endpoint_terminal {σ : Type*} {n : ℕ} (hn : 2<n) (endpoint : Endpoint n) :
    TerminalBound n (2*n-2) 2 (mixture (σ:=σ) n) := by
  intro pre top h hlen hcut hh hp hs hb ht
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hcut
  have hlen' : 2+h=n := by simpa using hlen
  have hh' : n-2=h := by omega
  have ha := hp a (by simp)
  have hab : Below a b := by simpa using hs
  have hbt := hb b (by simp)
  let f : Fin 3 → Poly σ := fun i => if i=0 then a else if i=1 then b-a else top-b
  have hf (i : Fin 3) : Positive (f i) := by
    dsimp [f]
    split
    · exact ha
    · split
      · exact (below_iff _ _).mp hab
      · exact (below_iff _ _).mp hbt
  have B := endpoint.subst f hf
  have hx : (shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))).map (aeval f) =
      [a,b]++List.replicate h top := by
    simp [shape3,f,hh',show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  rw [mixture_subst,hx,map_pow,map_mul,aeval_C,map_list_sum,hx] at B
  exact B

/-- The exact indexed rounded comparison in R1.H2, in arbitrary target
variables. The small and large local certificates may be supplied independently. -/
theorem h2_from_certificates
    (four : ∀ {τ : Type*} (A : Fin 4 → Poly τ), (∀ i, Positive (A i)) →
      (∀ i j, i≤j → Below (A i) (A j)) →
      Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6))
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    {σ : Type*} (n : ℕ) (hn : 4≤n) (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hs : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (C ((1/2:ℚ)^n)* ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S))
      ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)) := by
  let xs := List.ofFn A
  have hlen : xs.length=n := List.length_ofFn
  have hpos : ∀ x∈xs, Positive x := by
    simpa [xs] using hp
  have hord : xs.Pairwise Below := List.pairwise_ofFn.mpr fun _ _ hij => hs _ _ hij.le
  rw [←mixture_eq_indexed,←List.sum_ofFn]
  by_cases hn4 : n=4
  · subst n; simpa only [List.sum_ofFn] using four A hp hs
  by_cases hsmall : n<40
  · exact global_average_until (mixture_merge _ _ (by omega) (small n (by omega) hsmall))
      (endpoint_terminal (by omega) (ends n hn hsmall)) xs hlen (by omega) hpos hord
  · have step := mixture_merge (σ:=σ) _ _ (by omega) (large n (by omega))
    exact global_average (fun pre a z h hn hh => step pre a z h hn (by omega) hh)
      (mixture_diag (by omega)) xs hlen (by omega) hpos hord

#print axioms mixture_diag
#print axioms endpoint_terminal
#print axioms h2_from_certificates
end MO121687.Full
