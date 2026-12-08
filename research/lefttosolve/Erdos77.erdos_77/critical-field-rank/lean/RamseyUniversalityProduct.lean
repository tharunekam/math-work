module
prelude
public import Init.ByCases
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section

namespace Erdos77Universality

/-- A monochromatic vertex list, with no repetitions, supported in S. The pair
test follows the list order and therefore also applies to ordinary symmetric colorings. -/
structure Mono {V : Type} (R : V → V → Bool) (color : Bool) (S L : List V) : Prop where
  distinct : L.Nodup
  supported : L ⊆ S
  pairs : L.Pairwise (fun x y => R x y=color)

private theorem Mono.enlarge {V : Type} {R : V → V → Bool} {c} {A B L : List V}
    (h : Mono R c A L) (inc : A⊆B) : Mono R c B L :=
  ⟨h.distinct,fun _ hx => inc (h.supported hx),h.pairs⟩

/-- A failed embedding at scale m provides a large A and, after any one chosen
monochromatic list in A, a large disjoint B adjacent to it in that same color. -/
def Fork {V : Type} (R : V → V → Bool) (k m : Nat) (T : List V) : Prop :=
    ∃ (c : Bool) (A : List V), A.Nodup ∧ A⊆T ∧ m≤A.length ∧
      ∀ L, Mono R c A L → L.length≤k →
        ∃ B : List V, B.Nodup ∧ B⊆T ∧ m≤B.length ∧
          (∀ x∈L, ∀ y∈B, x≠y ∧ R x y=c)

def Splits {V : Type} (R : V → V → Bool) (k K : Nat) (S : List V) : Prop :=
  ∀ (T : List V), T.Nodup → T⊆S → ∀ m, 0<m → K*m≤T.length → Fork R k m T

private def Product {V : Type} (R : V → V → Bool) (c : Bool) (T : List V) (z : Nat) :=
  ∃ A B : List V, Mono R c T A ∧ Mono R (!c) T B ∧ z≤A.length*B.length

private theorem swap_product {V : Type} {R : V → V → Bool} {c T z}
    (h : Product R c T z) : Product R (!c) T z := by
  obtain ⟨A,B,a,b,sz⟩ := h
  exact ⟨B,A,b,by simpa using a,by simpa only [Nat.mul_comm B.length] using sz⟩

private theorem recolor {V : Type} {R : V → V → Bool} {c T z}
    (h : Product R c T z) (lead : Bool) : Product R lead T z := by
  cases c <;> cases lead
  · exact h
  · exact swap_product h
  · exact swap_product h
  · exact h

private theorem combine {V : Type} {R : V → V → Bool} {c} {T X Y : List V}
    (x : Mono R c T X) (y : Mono R c T Y)
    (edges : ∀ u∈X, ∀ v∈Y, u≠v ∧ R u v=c) : Mono R c T (X++Y) := by
  refine ⟨List.pairwise_append.mpr ⟨x.distinct,y.distinct,?_⟩,?_,
    List.pairwise_append.mpr ⟨x.pairs,y.pairs,?_⟩⟩
  · intro u hu v hv; exact (edges u hu v hv).1
  · intro a h
    exact (List.mem_append.mp h).elim (fun ha => x.supported ha) (fun hb => y.supported hb)
  · intro u hu v hv; exact (edges u hu v hv).2

/-- Product form of the usual Erdős–Hajnal doubling argument. The two lists
exhibited in each recursive piece need not be largest possible cliques. -/
theorem product_growth {V : Type} (R : V → V → Bool) (k K : Nat) (hK : 0<K)
    (S : List V) (cap : ∀ c L, Mono R c S L → L.length≤k) (split : Splits R k K S)
    (d : Nat) (T : List V) (uniq : T.Nodup) (sub : T⊆S) (large : K^d≤T.length) :
    ∀ lead : Bool, ∃ X Y : List V, Mono R lead T X ∧ Mono R (!lead) T Y ∧
      2^d≤X.length*Y.length := by
  induction d generalizing T with
  | zero =>
    cases T with
    | nil => simp at large
    | cons a rest =>
      intro lead
      have single (c : Bool) : Mono R c (a::rest) [a] :=
        ⟨by simp,fun _ hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)),by simp⟩
      exact ⟨[a],[a],single lead,single (!lead),by change 1≤1; exact Nat.le_refl 1⟩
  | succ d ih =>
    have size : K*K^d≤T.length := by simpa only [Nat.pow_succ,Nat.mul_comm K] using large
    obtain ⟨c,A,au,asub,asz,next⟩ := split T uniq sub _ (Nat.pow_pos hK) size
    obtain ⟨X,P,x,p,xp⟩ := ih A au (fun _ h => sub (asub h)) asz c
    have xT := x.enlarge asub
    obtain ⟨B,bu,bsub,bsz,cross⟩ := next X x (cap _ X (xT.enlarge sub))
    obtain ⟨Y,Q,y,q,yq⟩ := ih B bu (fun _ h => sub (bsub h)) bsz c
    have xy := combine xT (y.enlarge bsub) (fun a ha b hb => cross a ha b (y.supported hb))
    have result : Product R c T (2^(d+1)) := by
      by_cases le : P.length≤Q.length
      · refine ⟨X++Y,Q,xy,q.enlarge bsub,?_⟩
        have plus := Nat.add_le_add (Nat.le_trans xp (Nat.mul_le_mul_left _ le)) yq
        simpa only [List.length_append,Nat.add_mul,Nat.pow_succ,Nat.mul_two] using plus
      · have rev : Q.length≤P.length := by omega
        refine ⟨X++Y,P,xy,p.enlarge asub,?_⟩
        have plus := Nat.add_le_add xp (Nat.le_trans yq (Nat.mul_le_mul_left _ rev))
        simpa only [List.length_append,Nat.add_mul,Nat.pow_succ,Nat.mul_two] using plus
    exact recolor result

/-- Therefore simultaneous red/blue clique caps rule out this splitting behavior
on a sufficiently large host. -/
theorem forbidden_splits {V : Type} (R : V → V → Bool) (k K : Nat) (hK : 0<K)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (d : Nat) (large : K^d≤S.length) (gap : k*k<2^d) : ¬Splits R k K S := by
  intro split
  obtain ⟨X,Y,x,y,xy⟩ := product_growth R k K hK S cap split d S uniq (fun _ h => h) large true
  exact Nat.not_le_of_gt gap (Nat.le_trans xy (Nat.mul_le_mul (cap _ _ x) (cap _ _ y)))

end Erdos77Universality
#print axioms Erdos77Universality.product_growth
#print axioms Erdos77Universality.forbidden_splits
