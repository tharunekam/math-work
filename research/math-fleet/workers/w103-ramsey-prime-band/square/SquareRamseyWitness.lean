import ApexEndpointOrder
import ApexMinimum

/-! The full affine polarity graph with a class apex has p distinct neighbors
at every vertex. At the projective order, the Reiman bound controls the degree sum. -/
namespace Ramsey552.SquareRamseyWitness
open EdgePentagons RegularOrders PrimeFiber ApexEndpointNeighbors ApexEndpointOrder
open HostDeletion TuranComparison

private theorem full_minimum {p : Nat} (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p) :
    Minimum (ApexAmbient.graph (p:=p) (t:=p) id (fun _ _ eq=>eq) (Nat.le_refl _) prime) p := by
  intro x
  cases x with
  | inr i =>
    exact ⟨fun j => .inl (i,j),fun _ _ eq=>congrArg Prod.snd (Sum.inl.inj eq),fun _=>rfl⟩
  | inl u =>
    let f (j : Fin p) : Full p := if j=u.1 then .inr u.1 else .inl (neighbor pos u j)
    refine ⟨f,?_,?_⟩
    · intro i j eq
      by_cases hi : i=u.1 <;> by_cases hj : j=u.1
      · exact hi.trans hj.symm
      · simp [f,hi,hj] at eq
      · simp [f,hi,hj] at eq
      · exact congrArg Prod.fst (Sum.inl.inj (by simpa only [f,if_neg hi,if_neg hj] using eq))
    · intro j
      by_cases h : j=u.1
      · simp only [f,if_pos h];rfl
      · simp only [f,if_neg h]
        exact ⟨fun eq => h (congrArg Prod.fst eq).symm,neighbor_block pos u j⟩

private def label {p : Nat} (x : Full p) : Fin (p*p+p) :=
  glue (Sum.map encode id x)
private def unlabel {p : Nat} (pos : 0<p) (x : Fin (p*p+p)) : Full p :=
  Sum.map (decode pos) id (split x)

private theorem unlabel_label {p : Nat} (pos : 0<p) (x : Full p) :
    unlabel pos (label x)=x := by cases x <;> simp [label,unlabel,split_glue,decode_encode]

private theorem label_unlabel {p : Nat} (pos : 0<p) (x : Fin (p*p+p)) :
    label (unlabel pos x)=x := by
  rw [←glue_split (a:=p*p) (b:=p) x]
  cases split (a:=p*p) (b:=p) x <;> simp [label,unlabel,split_glue,encode_decode]

theorem at_order {p : Nat} (prime : TruncatedOrders.Prime p) :
    ∃ g : Graph (Fin (p*p+p)), Minimum g p := by
  have pos : 0<p := by have := prime.1;omega
  have div := PrimeCheck.divisor (by have := prime.1;omega) prime.2
  let G := ApexAmbient.graph (p:=p) (t:=p) id (fun _ _ eq=>eq) (Nat.le_refl _) div
  let H := transport G (unlabel pos) (fun x y eq=>
    (label_unlabel pos x).symm.trans ((congrArg label eq).trans (label_unlabel pos y)))
  refine ⟨H,?_⟩
  intro x
  obtain ⟨f,inj,edges⟩ := full_minimum pos div (unlabel pos x)
  refine ⟨fun j=>label (f j),fun i j eq=>inj i j (by simpa only [unlabel_label] using congrArg (unlabel pos) eq),?_⟩
  intro j
  change G.adj (unlabel pos x) (unlabel pos (label (f j)))
  rw [unlabel_label]
  exact edges j

theorem witness {p : Nat} (prime : TruncatedOrders.Prime p) :
    ∃ g : Graph (Fin (p*p+p)), ¬RamseyWitness.BlueStar g (p*p) := by
  obtain ⟨g,reg⟩ := at_order prime
  exact ⟨g,ApexEndpointOrder.excludes_blue_star g reg⟩

/-- At the projective order the directed edge count cannot exceed n(p+1). -/
theorem upper_at {p n : Nat} (size : n=p*p+p+1) (G : Graph (Fin n)) :
    directed G ≤ (n:Int)*(p+1) := by
  let E := directed G
  let N : Int := n
  let D : Int := (p:Int)+1
  have sq : E*E≤N*(E+N*(N-1)) := inside G id (fun _ _ e => e)
  have Npos : 0<N := by dsimp [N];omega
  have Dpos : 1≤D := by dsimp [D];omega
  have relation : D*(D-1)=N-1 := by
    dsimp [D,N]
    rw [size]
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind
  change E≤N*D
  by_cases done : E≤N*D
  · exact done
  · have cap := Int.mul_le_mul_of_nonneg_left Dpos (show 0≤N by omega)
    rw [Int.mul_one] at cap
    have strict := Int.mul_pos (show 0<E-N*D by omega) (show 0<E+N*D-N by omega)
    have identity : (E-N*D)*(E+N*D-N)= E*E-N*(E+N*(N-1)) := by
      rw [←relation]
      grind
    omega

private theorem total_with_entry {n : Nat} (f : Nat→Int) (d : Int) (j : Nat)
    (bound : ∀ i<n,d≤f i) :
    (n:Int)*d+(if j<n then f j-d else 0)≤CutIncidence.total n f := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih =>
    have prev := ih (fun i hi => bound i (by omega))
    have next := bound n (by omega)
    simp only [CutIncidence.total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    by_cases before : j<n
    · simp only [if_pos before] at prev
      rw [if_pos (show j<n+1 by omega)]
      omega
    · simp only [if_neg before] at prev
      by_cases last : j=n
      · subst j
        rw [if_pos (show n<n+1 by omega)]
        omega
      · rw [if_neg (show ¬j<n+1 by omega)]
        omega

/-- An upper bound equal to the sum of the pointwise lower bounds
forces each entry to attain its lower bound. -/
theorem constant_at_equality {n : Nat} (f : Fin n→Int) (d : Int)
    (floor : ∀ i,d≤f i) (cap : sumF f≤(n:Int)*d) (v : Fin n) : f v=d := by
  let F (j : Nat) : Int := if h : j<n then f ⟨j,h⟩ else 0
  have lower (j : Nat) (hj : j<n) : d≤F j := by simpa [F,hj] using floor ⟨j,hj⟩
  have slot := total_with_entry F d v.val lower
  change CutIncidence.total n F≤(n:Int)*d at cap
  simp only [if_pos v.isLt] at slot
  have eq : F v.val=f v := by simp [F,v.isLt]
  have low := floor v
  omega

/-- Combine the bounds below squares and at squares into the classical
integer-square-root bound, valid at every star size from two onwards. -/
theorem universal_from_squares (R : Nat→Nat)
    (below : ∀ {m p},m<p*p → R m≤m+p+1)
    (atSquare : ∀ {p},2≤p → R (p*p)≤p*p+p+1) {m : Nat} (large : 2≤m) :
    R m≤m+(m-1).sqrt+2 := by
  let p := (m-1).sqrt+1
  have covers : m≤p*p := by
    have h := Nat.lt_succ_sqrt (m-1)
    change m-1<p*p at h
    omega
  have two : 2≤p := by
    by_cases ok : 2≤p
    · exact ok
    · have one : p=1 := by dsimp [p] at *;omega
      rw [one] at covers
      omega
  have bound : R m≤m+p+1 := by
    by_cases short : m<p*p
    · exact below short
    · have equal : m=p*p := by omega
      calc
        R m = R (p*p) := congrArg R equal
        _ ≤ p*p+p+1 := atSquare two
        _ = _ := by rw [←equal]
  dsimp only [p] at bound
  omega

#print axioms universal_from_squares
#print axioms constant_at_equality
#print axioms at_order
#print axioms witness
#print axioms upper_at
end Ramsey552.SquareRamseyWitness
