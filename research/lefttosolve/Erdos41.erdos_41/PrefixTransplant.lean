module

public import Init

@[expose] public section
namespace Erdos41.PrefixTransplant

def Supported (P : Nat → Prop) (l : List Nat) := ∀ x ∈ l, P x

/-- List form of uniqueness up to permutation with repeated summands allowed. -/
def B3 (P : Nat → Prop) := ∀ u v : List Nat, Supported P u → Supported P v →
  u.length = 3 → v.length = 3 → u.sum = v.sum → u.Perm v

private theorem pad {P : Nat → Prop} (hP : B3 P) (seed : Nat) (hs : P seed)
    {u v : List Nat} (hu : Supported P u) (hv : Supported P v)
    (hl : u.length = v.length) (hh : u.length ≤ 3) (he : u.sum = v.sum) :
    u.Perm v := by
  let add := List.replicate (3-u.length) seed
  have ha : Supported P add := by
    intro x hx
    have h := List.eq_of_mem_replicate hx
    simpa [h] using hs
  have lift (l : List Nat) (h : Supported P l) : Supported P (add ++ l) := by
    intro x hx
    rcases List.mem_append.mp hx with h₁|h₂
    · exact ha _ h₁
    · exact h _ h₂
  apply (List.perm_append_left_iff add).mp
  apply hP _ _ (lift _ hu) (lift _ hv)
  · simp only [add, List.length_append, List.length_replicate]; omega
  · simp only [add, List.length_append, List.length_replicate]; omega
  · simp [he]

private theorem sum_bound (l : List Nat) (m : Nat) (h : ∀ x ∈ l, x ≤ m) :
    l.sum ≤ m*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem encoded_sum (r L : Nat) (t : List Nat) :
    (t.map (fun x => r+L*x)).sum = r*t.length + L*t.sum := by
  induction t with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
      Nat.mul_succ, Nat.mul_add]; omega

private theorem split_digits {a b i j k l r L : Nat}
    (ha : a < r) (hb : b < r) (hc : a + r*i < L) (hd : b + r*j < L)
    (hs : (a+r*i)+L*k = (b+r*j)+L*l) : a=b ∧ i=j ∧ k=l := by
  have he := congrArg (fun s => s % L) hs
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at he
  have hf := congrArg (fun s => s % r) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hf
  exact ⟨hf, Nat.mul_left_cancel (by omega : 0<r) (by omega),
    Nat.mul_left_cancel (by omega : 0<L) (by omega)⟩

/-- Every equal-sum triple on the graft splits into the same old multiset and
the same tail multiset. The statement covers all choices of how many entries
come from the old prefix, including zero and three. -/
theorem unique_graft_decompositions {P T : Nat → Prop} {M r L : Nat}
    (hP : B3 P) (hT : B3 T) (p t : Nat) (hp : P p) (ht : T t)
    (bounded : ∀ x, P x → x ≤ M) (hr : M*3 < r) (hL : r*3 < L)
    (u v y z : List Nat) (hu : Supported P u) (hv : Supported P v)
    (hy : Supported T y) (hz : Supported T z)
    (hn : u.length+y.length = 3) (hm : v.length+z.length = 3)
    (hs : (u ++ y.map (fun x => r+L*x)).sum = (v ++ z.map (fun x => r+L*x)).sum) :
    u.Perm v ∧ y.Perm z := by
  have bounds (a b : List Nat) (h : Supported P a) (hk : a.length+b.length=3) :
      a.sum < r ∧ a.sum+r*b.length < L := by
    have H (x : Nat) (hx : x ∈ a) := bounded x (h x hx)
    have H₁ := sum_bound a M H
    have H₂ := Nat.mul_le_mul_left M (by omega : a.length ≤ 3)
    have H₃ := sum_bound a r (fun x hx => by have := H x hx; omega)
    have H₄ : r*a.length+r*b.length=r*3 := by rw [← Nat.mul_add, hk]
    omega
  obtain ⟨hu₁,hu₂⟩ := bounds u y hu hn
  obtain ⟨hv₁,hv₂⟩ := bounds v z hv hm
  simp only [List.sum_append, encoded_sum, ← Nat.add_assoc] at hs
  obtain ⟨hc,hk,hq⟩ := split_digits hu₁ hv₁ hu₂ hv₂ hs
  exact ⟨pad hP p hp hu hv (by omega) (by omega) hc,
    pad hT t ht hy hz hk (by omega) hq⟩

def Graft (P T : Nat → Prop) (r L z : Nat) : Prop :=
  P z ∨ ∃ x, T x ∧ z = r+L*x

private theorem split_list {P T : Nat → Prop} {r L : Nat} (l : List Nat)
    (h : Supported (Graft P T r L) l) : ∃ u y, Supported P u ∧ Supported T y ∧
      l.Perm (u ++ y.map (fun x => r+L*x)) := by
  induction l with
  | nil => exact ⟨[],[],by simp [Supported],by simp [Supported],.nil⟩
  | cons a l ih =>
    obtain ⟨u,y,hu,hy,he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h a (by simp) with ha | ⟨x,hx,rfl⟩
    · refine ⟨a::u,y,?_,hy,he.cons a⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzu
      · exact ha
      · exact hu _ hzu
    · refine ⟨u,x::y,hu,?_,List.perm_cons_append_cons _ he⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hx
      · exact hy _ hzy

private theorem equal_sum {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b t => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

/-- An arbitrary bounded B₃ prefix can be planted ahead of a dilated copy of
any B₃ tail. Both predicates may describe infinite sets. -/
theorem graft_B3 {P T : Nat → Prop} {M r L : Nat} (hP : B3 P) (hT : B3 T)
    (p t : Nat) (hp : P p) (ht : T t) (bounded : ∀ x, P x → x ≤ M)
    (hr : M*3 < r) (hL : r*3 < L) : B3 (Graft P T r L) := by
  intro s w hs hw hl hm he
  obtain ⟨u,y,hu,hy,hs'⟩ := split_list s hs
  obtain ⟨v,z,hv,hz,hw'⟩ := split_list w hw
  have H := hs'.length_eq
  have H' := hw'.length_eq
  simp only [List.length_append, List.length_map] at H H'
  have heq := (equal_sum hs').symm.trans (he.trans (equal_sum hw'))
  obtain ⟨hold,htail⟩ := unique_graft_decompositions hP hT p t hp ht bounded hr hL
    u v y z hu hv hy hz (by omega) (by omega) heq
  exact hs'.trans ((hold.append (htail.map _)).trans hw'.symm)

#print axioms unique_graft_decompositions
#print axioms graft_B3
end Erdos41.PrefixTransplant
