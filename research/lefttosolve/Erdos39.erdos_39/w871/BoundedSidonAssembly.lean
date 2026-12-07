module
prelude
public import BoundedDyadicCodec
public import Init.Omega
public import Init.RCases

public section

namespace Erdos39.BoundedSidonAssembly

/-- A positive difference between two members of the same block identifies its
ordered endpoints uniquely, even if the second representation is in another block. -/
def UniqueInternalDifferences (A : Nat → Prop) (label : Nat → Nat) : Prop :=
  ∀ {a b u v : Nat}, A a → A b → A u → A v → a < b → u < v →
    label a = label b → label u = label v → b-a = v-u → a = u ∧ b = v

private theorem aligned {A : Nat → Prop} {label : Nat → Nat}
    (hd : UniqueInternalDifferences A label) {a b u v : Nat}
    (ha : A a) (hb : A b) (hu : A u) (hv : A v)
    (hs : a+b = u+v) (h₁ : label a = label u) (h₂ : label b = label v) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  by_cases h : a < u
  · obtain ⟨h₃,h₄⟩ := hd ha hu hv hb h (by omega) h₁ h₂.symm (by omega)
    exact Or.inr ⟨h₃,h₄.symm⟩
  · by_cases k : u < a
    · obtain ⟨h₃,h₄⟩ := hd hu ha hb hv k (by omega) h₁.symm h₂ (by omega)
      exact Or.inr ⟨h₄,h₃.symm⟩
    · exact Or.inl ⟨by omega, by omega⟩

def Encoded (J : Nat) (A : Nat → Prop) (x : Nat) : Prop :=
  ∃ a, A a ∧ BoundedDyadicCodec.encode J a = x

/-- Every sum in the encoded set has a unique unordered representation,
including sums whose summands are equal. -/
theorem encoded_is_sidon {J : Nat} {A : Nat → Prop} (hJ : 0 < J)
    (hpos : ∀ x, A x → 0 < x) (hcap : ∀ x, A x → x.log2 ≤ J)
    (hd : UniqueInternalDifferences A Nat.log2) {x y z w : Nat}
    (hx : Encoded J A x) (hy : Encoded J A y) (hz : Encoded J A z) (hw : Encoded J A w)
    (hs : x+y = z+w) : (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨hsum, hlabels⟩ := BoundedDyadicCodec.decode hJ
    (hpos a ha) (hpos b hb) (hpos u hu) (hpos v hv)
    (hcap a ha) (hcap b hb) (hcap u hu) (hcap v hv) hs
  rcases hlabels with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases aligned hd ha hb hu hv hsum h₁ h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rcases aligned hd ha hb hv hu (by omega) h₁ h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

/-- Encoding preserves the number of distinct chosen marks. -/
theorem encode_injective {J a b : Nat} (hJ : 0 < J) (ha : 0 < a) (hb : 0 < b)
    (hA : a.log2 ≤ J) (hB : b.log2 ≤ J)
    (he : BoundedDyadicCodec.encode J a = BoundedDyadicCodec.encode J b) : a=b := by
  obtain ⟨hs,_⟩ := BoundedDyadicCodec.decode hJ ha ha hb hb hA hA hB hB
    (show BoundedDyadicCodec.encode J a + BoundedDyadicCodec.encode J a =
      BoundedDyadicCodec.encode J b + BoundedDyadicCodec.encode J b by rw [he])
  omega

theorem scale123 : BoundedDyadicCodec.base 123=491 ∧ BoundedDyadicCodec.shift 123=123 := by decide

end Erdos39.BoundedSidonAssembly
