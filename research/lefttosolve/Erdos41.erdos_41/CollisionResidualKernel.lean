module
prelude
public import Init.Data.Nat.Basic
@[expose] public section
namespace Erdos41.CollisionResidualKernel

def ThreeMatch (A : Nat → Prop) : Prop :=
  ∀ a b c d e f : Nat, A a → A b → A c → A d → A e → A f →
    a + b + c = d + e + f → a = d ∨ a = e ∨ a = f

private theorem recover {ι : Type} {L R : ι → Nat}
    (hsep : ∀ i j, L i = R j → i = j) {i j k l : ι}
    (h : L i = R j ∨ L i = R k ∨ L i = R l) : L i = R i := by
  have step (x : ι) (he : L i = R x) : L i = R i := by
    have hx := hsep i x he
    subst x
    exact he
  exact h.elim (step _) (fun p => p.elim (step _) (step _))

theorem residual_three {ι : Type} {A : Nat → Prop} (hA : ThreeMatch A)
    (L R : ι → Nat) (hL : ∀ i, A (L i)) (hR : ∀ i, A (R i))
    (hsep : ∀ i j, L i = R j → i = j) (i j k : ι)
    (hs : L i + L j + L k = R i + R j + R k) :
    L i = R i ∧ L j = R j ∧ L k = R k := by
  have hj : L j + L i + L k = R i + R j + R k := (congrArg (· + L k) (Nat.add_comm ..)).trans hs
  have hk : L k + L i + L j = R i + R j + R k :=
    ((Nat.add_assoc ..).trans (Nat.add_comm ..)).trans hs
  exact ⟨recover hsep (hA _ _ _ _ _ _ (hL i) (hL j) (hL k) (hR i) (hR j) (hR k) hs),
    recover hsep (hA _ _ _ _ _ _ (hL j) (hL i) (hL k) (hR i) (hR j) (hR k) hj),
    recover hsep (hA _ _ _ _ _ _ (hL k) (hL i) (hL j) (hR i) (hR j) (hR k) hk)⟩

theorem positive_endpoint {A : Nat → Prop} (hA : ThreeMatch A)
    {a b c d b' c' d' : Nat}
    (hb : A b) (hc : A c) (hd : A d) (hb' : A b') (hc' : A c') (hd' : A d')
    (hnc : b ≠ c) (hnd : b ≠ d)
    (hs : a + (b+c'+d') = a + (b'+c+d)) : b = b' :=
  (hA _ _ _ _ _ _ hb hc' hd' hb' hc hd (Nat.add_left_cancel hs)).elim id
    (fun h => h.elim (fun e => False.elim (hnc e)) (fun e => False.elim (hnd e)))
end Erdos41.CollisionResidualKernel
#print axioms Erdos41.CollisionResidualKernel.residual_three
#print axioms Erdos41.CollisionResidualKernel.positive_endpoint
