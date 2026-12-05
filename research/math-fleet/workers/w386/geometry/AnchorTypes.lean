import W40Prefix
namespace W386Anchor
open W40Coloring

def packetB (a b c d : Bool) : Bool :=
  (a == b && b == c) || (a == b && c == d) || (b == c && c == d)

theorem packetB_of (a b c d : Bool)
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    packetB a b c d = true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [packetB]

def word (a b c d e f : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat

theorem left_mask : ∀ a b c d e f : Bool,
  packetB a b d true = true → packetB a c e true = true →
  packetB b c f true = true → packetB d e f true = true → a = false →
  word a b c d e f ∈ [0,32,48,52,56,60,62] := by decide +kernel

theorem right_mask : ∀ a b c d e f : Bool,
  packetB true a b d = true → packetB true a c e = true →
  packetB true b c f = true → packetB true d e f = true → f = false →
  word a b c d e f ∈ [0,1,3,7,11,15,31] := by decide +kernel

theorem all_four {h : Coloring} (hp : Packet h) {a b c d : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (u : h a b c = true) (v : h b c d = true) :
    h a b d = true ∧ h a c d = true := by
  rcases hp a b c d ab bc cd with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> simp_all

theorem left_type {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) {x a b c d : Point}
    (xa : x < a) (ab : a < b) (bc : b < c) (cd : c < d) (u : h a b c = true) (v : h b c d = true) :
    word (h x a b) (h x a c) (h x a d) (h x b c) (h x b d) (h x c d) ∈ [0,32,48,52,56,60,62] := by
  obtain ⟨w,z⟩ := all_four hp ab bc cd u v
  apply left_mask
  · simpa [u] using packetB_of _ _ _ _ (hp x a b c xa ab bc)
  · simpa [w] using packetB_of _ _ _ _ (hp x a b d xa ab (Fin.lt_trans bc cd))
  · simpa [z] using packetB_of _ _ _ _ (hp x a c d xa (Fin.lt_trans ab bc) cd)
  · simpa [v] using packetB_of _ _ _ _ (hp x b c d (Fin.lt_trans xa ab) bc cd)
  · cases e : h x a b with
    | false => rfl
    | true => exact False.elim (hn (Or.inl ⟨x,a,b,c,d,xa,ab,bc,cd,e,u,v⟩))

theorem right_type {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) {a b c d x : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (dx : d < x) (u : h a b c = true) (v : h b c d = true) :
    word (h a b x) (h a c x) (h a d x) (h b c x) (h b d x) (h c d x) ∈ [0,1,3,7,11,15,31] := by
  obtain ⟨w,z⟩ := all_four hp ab bc cd u v
  apply right_mask
  · simpa [u] using packetB_of _ _ _ _ (hp a b c x ab bc (Fin.lt_trans cd dx))
  · simpa [w] using packetB_of _ _ _ _ (hp a b d x ab (Fin.lt_trans bc cd) dx)
  · simpa [z] using packetB_of _ _ _ _ (hp a c d x (Fin.lt_trans ab bc) cd dx)
  · simpa [v] using packetB_of _ _ _ _ (hp b c d x bc cd dx)
  · cases e : h c d x with
    | false => rfl
    | true => exact False.elim (hn (Or.inl ⟨a,b,c,d,x,ab,bc,cd,dx,u,v,e⟩))

end W386Anchor
#print axioms W386Anchor.left_type
#print axioms W386Anchor.right_type

