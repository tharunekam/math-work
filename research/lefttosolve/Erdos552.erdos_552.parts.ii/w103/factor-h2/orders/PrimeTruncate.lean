import PrimeFiber

/-! Induced truncations of the prime fiber graph preserve one neighbor per full class other than one's own. -/
namespace Ramsey552.PrimeTruncate
open Ramsey552.EdgePentagons Ramsey552.PrimeFiber Ramsey552.RegularOrders

def AtLeast {V : Type} (g : Graph V) (d : Nat) : Prop :=
  ∀ v, ∃ f : Fin d → V, (∀ i j, f i=f j → i=j) ∧ ∀ i, g.adj v (f i)

private def otherClass {p q : Nat} (region : q≤p) (x : Fin p) (i : Fin (q-1)) : Fin p :=
  ⟨if i.val<x.val then i.val else i.val+1,by have := i.isLt;split <;> omega⟩

private theorem other_lt {p q : Nat} (region : q≤p) (x : Fin p) (i : Fin (q-1)) :
    (otherClass region x i).val<q := by
  dsimp [otherClass]; have := i.isLt;split <;> omega

private theorem other_ne {p q : Nat} (region : q≤p) (x : Fin p) (i : Fin (q-1)) :
    x≠otherClass region x i := by
  intro h
  have eq := congrArg Fin.val h
  dsimp only [otherClass] at eq; split at eq <;> omega

private theorem other_injective {p q : Nat} (region : q≤p) (x : Fin p) (i j : Fin (q-1))
    (h : otherClass region x i=otherClass region x j) : i=j := by
  have eq := congrArg Fin.val h
  apply Fin.ext
  dsimp only [otherClass] at eq;split at eq <;> split at eq <;> omega

private theorem block_neighbor {p : Nat} (pos : 0<p) (x : Vertex p p) (j : Fin p) :
    Block x (neighbor pos x j) := by
  unfold Block neighbor residue
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  obtain ⟨m,hm⟩ := Int.dvd_emod_sub_self (x:=(x.1.val : Int)*j.val-x.2.val) (m:=(p : Int))
  exact ⟨m,by omega⟩

def fullGraph {p : Nat} (prime : PrimeRuler.PrimeDivisor p) : Graph (Vertex p p) :=
  PrimeFiber.graph (fun a b => a≠b) (fun h => Ne.symm h) (fun _ h => h rfl) (Nat.le_refl p) prime

/-- Arbitrary retained vertices outside the q full classes do not affect the lower bound. -/
theorem on_kept {V : Type} {q p : Nat} (region : q≤p) (pos : 0<p)
    (prime : PrimeRuler.PrimeDivisor p) (keep : V → Vertex p p)
    (inj : ∀ x y, keep x=keep y → x=y)
    (covers : ∀ u : Vertex p p, u.1.val<q → ∃ z, keep z=u) :
    AtLeast (transport (fullGraph prime) keep inj) (q-1) := by
  classical
  intro x
  let toClass := otherClass region (keep x).1
  let target (i : Fin (q-1)) := neighbor pos (keep x) (toClass i)
  have stays (i : Fin (q-1)) : ∃ z, keep z=target i := covers _ (other_lt region (keep x).1 i)
  let f := fun i => Classical.choose (stays i)
  have hf (i : Fin (q-1)) : keep (f i)=target i := Classical.choose_spec (stays i)
  refine ⟨f,?_,?_⟩
  · intro i j h
    have same := (hf i).symm.trans ((congrArg keep h).trans (hf j))
    exact other_injective region (keep x).1 i j (congrArg Prod.fst same)
  · intro i
    change (keep x).1≠(keep (f i)).1 ∧ Block (keep x) (keep (f i))
    rw [hf i]
    exact ⟨other_ne region (keep x).1 i,block_neighbor pos _ _⟩

/-- Encode whole classes consecutively and retain only the first n vertices. -/
def initialSegment {n p : Nat} (pos : 0<p) (room : n≤p*p) (x : Fin n) : Vertex p p :=
  decode pos ⟨x.val,Nat.lt_of_lt_of_le x.isLt room⟩

private theorem initialSegment_injective {n p : Nat} (pos : 0<p) (room : n≤p*p)
    (x y : Fin n) (e : initialSegment pos room x=initialSegment pos room y) : x=y := by
  have eq := congrArg encode e
  simp only [initialSegment,encode_decode] at eq
  exact Fin.ext (congrArg (fun z : Fin (p*p) => z.val) eq)

private theorem initialSegment_covers {n p : Nat} (pos : 0<p) (room : n≤p*p)
    (u : Vertex p p) (whole : u.1.val<n/p) : ∃ z, initialSegment pos room z=u := by
  have first := Nat.mul_le_mul_right p (show u.1.val+1≤n/p from whole)
  have last := Nat.div_mul_le_self n p
  rw [Nat.add_mul,Nat.one_mul] at first
  have below : u.2.val+u.1.val*p<n := by have := u.2.isLt;omega
  exact ⟨⟨(encode u).val,below⟩,decode_encode pos u⟩

theorem possible {n p : Nat} (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p)
    (room : n≤p*p) : ∃ g : Graph (Fin n), AtLeast g (n/p-1) := by
  have region : n/p≤p := by
    have h := Nat.div_le_div_right (c:=p) room
    simpa only [Nat.mul_div_cancel _ pos] using h
  exact ⟨_,on_kept region pos prime (initialSegment pos room)
    (initialSegment_injective pos room) (initialSegment_covers pos room)⟩

#print axioms on_kept
#print axioms possible
end Ramsey552.PrimeTruncate
