module
prelude
public import SevenPairObstructions
public import FrontierInsertionIff

@[expose] public section
namespace Erdos41.SevenPairClassification
open PrefixTransplant SevenPairObstructions

private def choose (x a : Nat) : Bool → Nat
  | false => a
  | true => x

private theorem encode {A : Nat → Prop} (s x a : Nat) (hs : A s) (h : a=x ∨ A a) :
    ∃i : Bool,∃z : Nat,A z ∧ a=choose x z i := by
  rcases h with rfl|ha
  · exact ⟨true,s,hs,rfl⟩
  · exact ⟨false,a,ha,rfl⟩

private theorem classify1 {A : Nat → Prop} (s x y a b c d e : Nat) (hs : A s) (xy : x<y)
    (below : ∀a,A a → a<x) (single : B3 (fun a => a=y ∨ A a))
    (ha : a=x ∨ A a) (hb : b=x ∨ A b) (hc : c=x ∨ A c) (hd : d=x ∨ A d) (he : e=x ∨ A e)
    (eq : y+a+b=c+d+e) : Obstruction A x y := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s x b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  obtain ⟨id,d₀,hd₀,rfl⟩ := encode s x d hs hd
  obtain ⟨ie,e₀,he₀,rfl⟩ := encode s x e hs he
  have fy (a : Nat) (ha : A a) : y≠a := by have h := below a ha; omega
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  have ld := below d₀ hd₀
  have le := below e₀ he₀
  cases ia <;> cases ib <;> cases ic <;> cases id <;> cases ie <;> simp only [choose] at eq
  · exact False.elim (collide single y a₀ b₀ c₀ d₀ e₀
      (Or.inl rfl) (Or.inr ha₀) (Or.inr hb₀) (Or.inr hc₀) (Or.inr hd₀) (Or.inr he₀)
      (fy c₀ hc₀) (fy d₀ hd₀) (fy e₀ he₀) (by omega))
  · exact .unit c₀ d₀ a₀ b₀ hc₀ hd₀ ha₀ hb₀ (by omega)
  · exact .unit c₀ e₀ a₀ b₀ hc₀ he₀ ha₀ hb₀ (by omega)
  · exact .twoOne a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)
  · exact .unit d₀ e₀ a₀ b₀ hd₀ he₀ ha₀ hb₀ (by omega)
  · exact .twoOne a₀ b₀ d₀ ha₀ hb₀ hd₀ (by omega)
  · exact .twoOne a₀ b₀ e₀ ha₀ hb₀ he₀ (by omega)
  · exact .threeOne a₀ b₀ ha₀ hb₀ (by omega)
  · exact .together a₀ c₀ d₀ e₀ ha₀ hc₀ hd₀ he₀ (by omega)
  · exact False.elim (collide single y a₀ s c₀ d₀ s
      (Or.inl rfl) (Or.inr ha₀) (Or.inr hs) (Or.inr hc₀) (Or.inr hd₀) (Or.inr hs)
      (fy c₀ hc₀) (fy d₀ hd₀) (fy s hs) (by omega))
  · exact False.elim (collide single y a₀ s c₀ e₀ s
      (Or.inl rfl) (Or.inr ha₀) (Or.inr hs) (Or.inr hc₀) (Or.inr he₀) (Or.inr hs)
      (fy c₀ hc₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .unit c₀ s a₀ s hc₀ hs ha₀ hs (by omega)
  · exact False.elim (collide single y a₀ s d₀ e₀ s
      (Or.inl rfl) (Or.inr ha₀) (Or.inr hs) (Or.inr hd₀) (Or.inr he₀) (Or.inr hs)
      (fy d₀ hd₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .unit d₀ s a₀ s hd₀ hs ha₀ hs (by omega)
  · exact .unit e₀ s a₀ s he₀ hs ha₀ hs (by omega)
  · exact .twoOne a₀ s s ha₀ hs hs (by omega)
  · exact .together b₀ c₀ d₀ e₀ hb₀ hc₀ hd₀ he₀ (by omega)
  · exact False.elim (collide single y b₀ s c₀ d₀ s
      (Or.inl rfl) (Or.inr hb₀) (Or.inr hs) (Or.inr hc₀) (Or.inr hd₀) (Or.inr hs)
      (fy c₀ hc₀) (fy d₀ hd₀) (fy s hs) (by omega))
  · exact False.elim (collide single y b₀ s c₀ e₀ s
      (Or.inl rfl) (Or.inr hb₀) (Or.inr hs) (Or.inr hc₀) (Or.inr he₀) (Or.inr hs)
      (fy c₀ hc₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .unit c₀ s b₀ s hc₀ hs hb₀ hs (by omega)
  · exact False.elim (collide single y b₀ s d₀ e₀ s
      (Or.inl rfl) (Or.inr hb₀) (Or.inr hs) (Or.inr hd₀) (Or.inr he₀) (Or.inr hs)
      (fy d₀ hd₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .unit d₀ s b₀ s hd₀ hs hb₀ hs (by omega)
  · exact .unit e₀ s b₀ s he₀ hs hb₀ hs (by omega)
  · exact .twoOne b₀ s s hb₀ hs hs (by omega)
  · omega
  · exact .together s c₀ d₀ s hs hc₀ hd₀ hs (by omega)
  · exact .together s c₀ e₀ s hs hc₀ he₀ hs (by omega)
  · exact False.elim (collide single y s s c₀ s s
      (Or.inl rfl) (Or.inr hs) (Or.inr hs) (Or.inr hc₀) (Or.inr hs) (Or.inr hs)
      (fy c₀ hc₀) (fy s hs) (fy s hs) (by omega))
  · exact .together s d₀ e₀ s hs hd₀ he₀ hs (by omega)
  · exact False.elim (collide single y s s d₀ s s
      (Or.inl rfl) (Or.inr hs) (Or.inr hs) (Or.inr hd₀) (Or.inr hs) (Or.inr hs)
      (fy d₀ hd₀) (fy s hs) (fy s hs) (by omega))
  · exact False.elim (collide single y s s e₀ s s
      (Or.inl rfl) (Or.inr hs) (Or.inr hs) (Or.inr he₀) (Or.inr hs) (Or.inr hs)
      (fy e₀ he₀) (fy s hs) (fy s hs) (by omega))
  · exact .unit s s s s hs hs hs hs (by omega)

private theorem classify2 {A : Nat → Prop} (s x y a c d e : Nat) (hs : A s) (xy : x<y)
    (below : ∀a,A a → a<x) (single : B3 (fun a => a=y ∨ A a))
    (ha : a=x ∨ A a) (hc : c=x ∨ A c) (hd : d=x ∨ A d) (he : e=x ∨ A e)
    (eq : y+y+a=c+d+e) : Obstruction A x y := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s x a hs ha
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s x c hs hc
  obtain ⟨id,d₀,hd₀,rfl⟩ := encode s x d hs hd
  obtain ⟨ie,e₀,he₀,rfl⟩ := encode s x e hs he
  have fy (a : Nat) (ha : A a) : y≠a := by have h := below a ha; omega
  have la := below a₀ ha₀
  have lc := below c₀ hc₀
  have ld := below d₀ hd₀
  have le := below e₀ he₀
  cases ia <;> cases ic <;> cases id <;> cases ie <;> simp only [choose] at eq
  · exact False.elim (collide single y y a₀ c₀ d₀ e₀
      (Or.inl rfl) (Or.inl rfl) (Or.inr ha₀) (Or.inr hc₀) (Or.inr hd₀) (Or.inr he₀)
      (fy c₀ hc₀) (fy d₀ hd₀) (fy e₀ he₀) (by omega))
  · exact .oneTwo c₀ d₀ a₀ hc₀ hd₀ ha₀ (by omega)
  · exact .oneTwo c₀ e₀ a₀ hc₀ he₀ ha₀ (by omega)
  · exact .twoTwo c₀ a₀ hc₀ ha₀ (by omega)
  · exact .oneTwo d₀ e₀ a₀ hd₀ he₀ ha₀ (by omega)
  · exact .twoTwo d₀ a₀ hd₀ ha₀ (by omega)
  · exact .twoTwo e₀ a₀ he₀ ha₀ (by omega)
  · exact .threeTwo a₀ ha₀ (by omega)
  · omega
  · exact False.elim (collide single y y s c₀ d₀ s
      (Or.inl rfl) (Or.inl rfl) (Or.inr hs) (Or.inr hc₀) (Or.inr hd₀) (Or.inr hs)
      (fy c₀ hc₀) (fy d₀ hd₀) (fy s hs) (by omega))
  · exact False.elim (collide single y y s c₀ e₀ s
      (Or.inl rfl) (Or.inl rfl) (Or.inr hs) (Or.inr hc₀) (Or.inr he₀) (Or.inr hs)
      (fy c₀ hc₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .oneTwo c₀ s s hc₀ hs hs (by omega)
  · exact False.elim (collide single y y s d₀ e₀ s
      (Or.inl rfl) (Or.inl rfl) (Or.inr hs) (Or.inr hd₀) (Or.inr he₀) (Or.inr hs)
      (fy d₀ hd₀) (fy e₀ he₀) (fy s hs) (by omega))
  · exact .oneTwo d₀ s s hd₀ hs hs (by omega)
  · exact .oneTwo e₀ s s he₀ hs hs (by omega)
  · exact .twoTwo s s hs hs (by omega)

/-- For individually admissible fresh points in increasing order, the
seven explicit comparisons are the complete compatibility graph. -/
theorem iff_no_obstruction (row : List Nat) (s x y : Nat) (hs : s∈row)
    (lower : ∀a∈row,a<x) (xy : x<y)
    (one : B3 (fun z => z∈x::row)) (two : B3 (fun z => z∈y::row)) :
    B3 (fun z => z∈y::x::row) ↔ ¬Obstruction (fun z => z∈row) x y := by
  constructor
  · intro full ob
    apply excludes full _ _ (Nat.ne_of_lt xy) _ _ ob
    · intro a ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
    · intro a ha
      exact Nat.ne_of_gt (lower a ha)
    · simp
    · simp
  · intro clean
    have sy : B3 (fun a => a=y ∨ a∈row) := by
      simpa only [List.mem_cons] using two
    have hp : ∀a∈x::row,a<y := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact xy
      · exact (lower a ha).trans xy
    apply (FrontierInsertionIff.insert_iff (x::row) y x (by simp) one hp).mpr
    constructor
    · cases bit : (FrontierBitset.blocked (x::row)).testBit y with
      | false => rfl
      | true =>
        obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,eq⟩ := FrontierBitset.blocked_witness _ _ bit
        exact False.elim (clean (classify1 s x y a b c d e hs xy lower sy
          (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc)
          (List.mem_cons.mp hd) (List.mem_cons.mp he) eq))
    · cases bit : (FrontierExactBitset.twiceMask (x::row)).testBit (2*y) with
      | false => rfl
      | true =>
        obtain ⟨a,ha,h⟩ := FrontierBitset.right_witness (FrontierBitset.old3 (x::row)) (x::row) (2*y) bit
        obtain ⟨c,hc,d,hd,e,he,eq⟩ := FrontierBitset.old3_witness (x::row) (a+2*y) h
        exact False.elim (clean (classify2 s x y a c d e hs xy lower sy
          (List.mem_cons.mp ha) (List.mem_cons.mp hc) (List.mem_cons.mp hd) (List.mem_cons.mp he) (by omega)))

end Erdos41.SevenPairClassification
#print axioms Erdos41.SevenPairClassification.iff_no_obstruction
