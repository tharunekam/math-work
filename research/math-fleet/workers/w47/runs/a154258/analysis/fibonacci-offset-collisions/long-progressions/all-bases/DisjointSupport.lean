import AxisCapacity
namespace A154258.SeparatedProgressions
open A154258.ShiftDifference

def separated (width : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun x => xs.all (fun y => decide (x<y → width≤y-x)))

theorem list_separation {width x y : ℕ} {xs : List ℕ}
    (cert : separated width xs = true) (hx : x∈xs) (hy : y∈xs) (order : x<y) :
    width≤y-x := by
  have a := List.all_eq_true.mp cert x hx
  exact (of_decide_eq_true (List.all_eq_true.mp a y hy)) order

/-- A residue bucket covers every eligible bounded shift, and its ordered entries are far apart. -/
theorem universal_shift_gap {D width K t u : ℕ} (dp : 0<D) (tp : 0<t) (lt : t*D<width)
    (axis : AxisFree (t*D)) (big : 6≤K) (range : t*D<Nat.fib (K-3))
    (bucket : ℕ → List ℕ)
    (cover : ∀ i j, Eligible i j → i≤2*K → j≤K → shift i j ∈ bucket (shift i j % D))
    (separate : ∀ r, r<D → separated width (bucket r)=true)
    (a : Off u) (b : Off (u+t*D)) : False := by
  obtain ⟨⟨i,j,ix,ib,jb,first⟩,⟨s,v,sx,sb,vb,second⟩⟩ := both_bounded big range axis a b
  have p := cover i j ix ib jb
  have q := cover s v sx sb vb
  rw [first] at p
  rw [second] at q
  have eq : (u+t*D)%D=u%D := by simp [Nat.add_mod]
  rw [eq] at q
  have pos := Nat.mul_pos tp dp
  have viol := list_separation (separate (u%D) (Nat.mod_lt _ dp)) p q (by omega)
  omega

def Residual (n p : ℕ) : Prop := ∃ h, Off h ∧ p+h=n

/-- Disjointness of complete integer residual sets along the progression. -/
theorem progression_every_base {D L : ℕ}
    (separate : ∀ t u, 0<t → t<L → Off u → Off (u+t*D) → False)
    {n p i j : ℕ} (ij : i<j) (span : j-i<L)
    (a : Residual (n+i*D) p) (b : Residual (n+j*D) p) : False := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  have add : i+(j-i)=j := by omega
  have dist : n+i*D+(j-i)*D=n+j*D := by rw [Nat.add_assoc,←Nat.add_mul,add]
  have comp : v=u+(j-i)*D := by omega
  exact separate (j-i) u (by omega) span hu (comp ▸ hv)

#print axioms universal_shift_gap
#print axioms progression_every_base
end A154258.SeparatedProgressions
