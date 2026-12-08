module

public import RawSquareDegrees

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

variable {n : Nat} {G : Graph n}

private def row (x y z w : Bool) (i : Fin 4) := if i=0 then x else if i=1 then y else if i=2 then z else w

private theorem eta {A : Type} (f : Fin 4 → A) (i : Fin 4) :
    (if i=0 then f 0 else if i=1 then f 1 else if i=2 then f 2 else f 3)=f i := by
  have idx : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases idx i with rfl|rfl|rfl|rfl <;> rfl

private theorem even_hits_even (S : Square G) (u : Fin n) (a b : Fin 4)
    (ha : G.edge u (S.core a)=true) (hb : G.edge u (S.core b)=true) : a.val%2=b.val%2 := by
  apply Classical.byContradiction
  intro opp
  have ne : S.core a≠S.core b := fun e => opp (congrArg (fun x : Fin 4 => x.val%2) (S.injective e))
  exact ((S.whole a _ ne).mpr ⟨b,rfl,opp⟩) ⟨u,(G.symm _ _).trans ha,(G.symm _ _).trans hb⟩

private theorem row_class : ∀ a : Fin 4, ∀ x y z w : Bool, let r := row x y z w
    (∀ b c,r b=true → r c=true → b.val%2=c.val%2) →
    (r (firstAcross a)).toNat+(r (secondAcross a)).toNat=1 →
    ∃ b, a.val%2≠b.val%2 ∧ ∀ c, r c=true ↔ b=c := by dsimp only; decide

private theorem normalize : ∀ a b c d : Fin 4, let f := tableFour a b c d
    (∀ t,t.val%2≠(f t).val%2) → (∀ t,f (f t)=t) → ∃ k : Bool,∀t,f t=alternate k t := by dsimp only; decide

/-- In every odd-degree whole leave square, original internal adjacency is
an alternating perfect matching even when the vertex degrees may differ. -/
theorem raw_internal_matching (S : Square G) (odd : ∀ a,degree G (S.core a)%2=1) :
    ∃ k : Bool, ∀ a b, G.edge (S.core a) (S.core b)=true ↔ alternate k a=b := by
  let E (a b : Fin 4) := G.edge (S.core a) (S.core b)
  have each (a : Fin 4) : ∃ b, a.val%2≠b.val%2 ∧ ∀ c,E a c=true ↔ b=c := by
    have h := row_class a (E a 0) (E a 1) (E a 2) (E a 3)
    dsimp only at h
    have defn : row (E a 0) (E a 1) (E a 2) (E a 3)=E a := funext (eta (E a))
    rw [defn] at h
    exact h (even_hits_even S _) (odd_internal_count S a (odd a))
  let f (a : Fin 4) := Classical.choose (each a)
  have p (a) := Classical.choose_spec (each a)
  have invol (a) : f (f a)=a := (p (f a)).2 _ |>.mp ((G.symm _ _).trans (((p a).2 _).mpr rfl))
  have h := normalize (f 0) (f 1) (f 2) (f 3)
  dsimp only at h
  have f_eq : tableFour (f 0) (f 1) (f 2) (f 3)=f := funext (eta f)
  rw [f_eq] at h
  obtain ⟨k,m⟩ := h (fun a => (p a).1) invol
  exact ⟨k,fun a b => by rw [←m]; exact (p a).2 b⟩

/-- The common odd degree within one marked leave square is a consequence
of the host commutator and the matching. -/
theorem degree_constant_on_square (S : Square G) (odd : ∀ a,degree G (S.core a)%2=1) (a b : Fin 4) :
    degree G (S.core a)=degree G (S.core b) := by
  obtain ⟨k,match_⟩ := raw_internal_matching S odd
  let bit (a b : Fin 4) := (decide (alternate k a=b)).toNat
  have formula (a b : Fin 4) : adjacency G (S.core a) (S.core b)=bit a b := by
    apply congrArg Bool.toNat
    exact Bool.eq_iff_iff.mpr (by simpa using match_ a b)
  have comm : ∀ (k : Bool) (a b : Fin 4),
    (decide (alternate k a=firstAcross b)).toNat+(decide (alternate k a=secondAcross b)).toNat =
    (decide (alternate k (firstAcross a)=b)).toNat+(decide (alternate k (secondAcross a)=b)).toNat := by decide
  have nonedge (x y : Fin 4) (h : alternate k x≠y) : degree G (S.core x)=degree G (S.core y) := by
    have eq := local_commutator S S x y
    simp only [formula,bit,decide_eq_false h,Bool.toNat_false,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at eq
    rw [comm] at eq
    omega
  have via : ∀ (k : Bool) (a b : Fin 4), alternate k a≠b ∨ ∃ c, alternate k a≠c ∧ alternate k c≠b := by decide
  rcases via k a b with h|⟨c,ha,hb⟩
  · exact nonedge a b h
  · exact (nonedge a c ha).trans (nonedge c b hb)

private theorem sum4 (f : Fin 4 → Nat) :
    finiteSum f=f 0+(f 1+(f 2+f 3)) := by
  change f 0+(f 1+(f 2+(f 3+0)))=_
  omega

private theorem sum_twice (f : Fin 4 → Nat) :
    finiteSum (fun b => f (firstAcross b)+f (secondAcross b))=2*finiteSum f := by
  rw [sum4,sum4]
  change (f 1+f 3)+((f 0+f 2)+((f 1+f 3)+(f 0+f 2)))=_
  omega

private theorem row_limit (T : Square G) (u : Fin n) :
    finiteSum (fun b => adjacency G u (T.core b))≤2 := by
  let f (b : Fin 4) := G.edge u (T.core b)
  have conflicts (a b : Fin 4) (opp : a.val%2≠b.val%2) :
      ¬(f a=true ∧ f b=true) := fun h => opp (even_hits_even T u a b h.1 h.2)
  have first := conflicts 0 1 (by decide)
  have second := conflicts 2 3 (by decide)
  rw [sum4]
  change (f 0).toNat+((f 1).toNat+((f 2).toNat+(f 3).toNat))≤2
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> cases h₃ : f 3 <;> simp_all

/-- Any two entire odd-degree leave squares in the same finite simple
four-cycle-free host have the same degree, including distinct components.
The exterior degree and the number of squares are unrestricted. -/
theorem odd_squares_same_degree (S T : Square G)
    (oddS : ∀ a,degree G (S.core a)%2=1) (oddT : ∀ b,degree G (T.core b)%2=1) (a b : Fin 4) :
    degree G (S.core a)=degree G (T.core b) := by
  let X (r c : Fin 4) := adjacency G (S.core r) (T.core c)
  let ds := degree G (S.core a)
  let dt := degree G (T.core b)
  let links := finiteSum (fun r => finiteSum (X r))
  have per (r c : Fin 4) : X r (firstAcross c)+X r (secondAcross c)+dt+ds*X r c =
      X (firstAcross r) c+X (secondAcross r) c+ds+dt*X r c := by
    have h := local_commutator S T r c
    rw [degree_constant_on_square S oddS r a,degree_constant_on_square T oddT c b,Nat.mul_comm (adjacency G _ _) (degree G (T.core b))] at h
    exact h
  have cols : finiteSum (fun r => finiteSum (fun c => X r (firstAcross c)+X r (secondAcross c)))=2*links := by
    rw [sum_congr (fun r => sum_twice (X r)),sum_scale]
  have rows : finiteSum (fun r => finiteSum (fun c => X (firstAcross r) c+X (secondAcross r) c))=2*links := by
    rw [sum_swap,sum_congr (fun c => sum_twice (fun r => X r c)),sum_scale,sum_swap]
  have h := sum_congr (fun r => sum_congr (per r))
  have sum_const4 (c : Nat) : finiteSum (fun _ : Fin 4 => finiteSum (fun _ : Fin 4 => c))=16*c := by
    rw [sum_const,sum_const]; omega
  have scale (c : Nat) : finiteSum (fun r => finiteSum (fun b => c*X r b))=c*links := by simp only [sum_scale]; rfl
  rw [sum_congr (fun r => sum_add _ _),sum_add,scale,sum_congr (fun r => sum_add _ _),sum_add,cols,sum_const4,
      sum_congr (fun r => sum_add _ _),sum_add,scale,sum_congr (fun r => sum_add _ _),sum_add,rows,sum_const4] at h
  have upper : links≤8 := by
    rw [show links=finiteSum (fun r => finiteSum (X r)) from rfl,sum4]
    have h₀ := row_limit T (S.core 0)
    have h₁ := row_limit T (S.core 1)
    have h₂ := row_limit T (S.core 2)
    have h₃ := row_limit T (S.core 3)
    change finiteSum (X 0)≤2 at h₀
    change finiteSum (X 1)≤2 at h₁
    change finiteSum (X 2)≤2 at h₂
    change finiteSum (X 3)≤2 at h₃
    omega
  have shift : 16-links+links=16 := by omega
  have factor (c : Nat) : (16-links)*c+c*links=16*c := by
    rw [Nat.mul_comm c links,←Nat.add_mul,shift]
  have eq : (16-links)*ds=(16-links)*dt := by have := factor ds; have := factor dt; omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<16-links) eq

#print axioms raw_internal_matching
#print axioms degree_constant_on_square
#print axioms odd_squares_same_degree

end Erdos552.RawSquareHost
