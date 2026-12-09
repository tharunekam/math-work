import E39ResidueSelection
import E39IndexTwelveDeficit

namespace DenseSidon.MixedRadix.IndexTwelveTags

/-- Four colors suffice for every hard volume ratio at index twelve. -/
def color (X : ℕ) : ℕ := (X^3).log2%4

theorem hard_colors {X Y : ℕ} (hx : 24≤X) (hy : 12≤Y)
    (active : Y+1≤IndexTwelve.labels X+IndexTwelve.labels Y)
    (hard : 0<IndexTwelve.required X Y) : color X≠color Y := by
  obtain ⟨near,far,_⟩ := IndexTwelve.critical_band hx hy active hard
  have a : 4*Y≤3*X := by omega
  have b : X≤2*Y := by omega
  have lcube := Nat.pow_le_pow_left a 3
  have ucube := Nat.pow_le_pow_left b 3
  have lo : 2*Y^3≤X^3 := by nlinarith [lcube,Nat.zero_le (Y^3)]
  have hi : X^3≤8*Y^3 := by nlinarith [ucube]
  have yp : 0<Y^3 := pow_pos (by omega) _
  have xp : 0<X^3 := pow_pos (by omega) _
  have left : (Y^3).log2+1≤(X^3).log2 := (Nat.le_log2 xp.ne').mpr (calc
    _ = 2*(2^(Y^3).log2) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ 2*(Y^3) := Nat.mul_le_mul_left _ (Nat.log2_self_le yp.ne')
    _ ≤ _ := lo)
  have right : (X^3).log2≤(Y^3).log2+3 := Nat.le_of_lt_succ ((Nat.log2_lt xp.ne').mpr (calc
    _ ≤ 8*Y^3 := hi
    _ < 8*2^((Y^3).log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
    _ = 2^((Y^3).log2+3+1) := by
      rw [show (Y^3).log2+3+1=3+((Y^3).log2+1) by omega,Nat.pow_add] <;> rfl))
  unfold color
  omega

def tag (M i p : ℕ) : ℕ := p%M + (2*M)*(i*(p%M))
def limit (M : ℕ) : ℕ := (2*M)*(4*M+1)
def pack (M i p w : ℕ) : ℕ := (2*limit M)*w+tag M i p

theorem tag_lt {M i p : ℕ} (hm : 0<M) (hi : i<4) : tag M i p<limit M := by
  have hr := Nat.mod_lt p hm
  have z : i*(p%M)≤4*M := Nat.mul_le_mul (by omega) hr.le
  have bound := Nat.mul_le_mul_left (2*M) z
  unfold tag limit
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Multiplication by a common radix and addition of a small tag preserve
the previous word to within one unit at the enlarged scale. -/
theorem pack_bounds {M i p w : ℕ} (hm : 0<M) (hi : i<4) :
    (2*limit M)*w≤pack M i p w ∧ pack M i p w<(2*limit M)*(w+1) := by
  have bound := tag_lt (p:=p) hm hi
  unfold pack
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem split {B a b s t : ℕ} (pos : 0<B) (hs : s<B) (ht : t<B)
    (eq : B*a+s=B*b+t) : a=b ∧ s=t := by
  have small := congrArg (fun x => x%B) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] at small
  have same : B*a=B*b := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left pos same,small⟩

/-- The unweighted and color-weighted residue sums determine the individual
large and small residues as soon as their two colors differ. -/
theorem decode_tags {M i j a b c d : ℕ} (hm : 0<M) (distinct : i≠j)
    (eq : tag M i a+tag M j b=tag M i c+tag M j d) : a%M=c%M ∧ b%M=d%M := by
  have re (x y : ℕ) : tag M i x+tag M j y=
      (2*M)*(i*(x%M)+j*(y%M))+(x%M+y%M) := by unfold tag; ring
  rw [re a b,re c d] at eq
  have a0 := Nat.mod_lt a hm
  have b0 := Nat.mod_lt b hm
  have c0 := Nat.mod_lt c hm
  have d0 := Nat.mod_lt d hm
  obtain ⟨weighted,total⟩ := split (by omega : 0<2*M) (by omega) (by omega) eq
  let A := a%M
  let B := b%M
  let C := c%M
  let D := d%M
  have t : (A:ℤ)+(B:ℤ)=(C:ℤ)+(D:ℤ) := by exact_mod_cast total
  have w : (i:ℤ)*(A:ℤ)+(j:ℤ)*(B:ℤ)=(i:ℤ)*(C:ℤ)+(j:ℤ)*(D:ℤ) := by exact_mod_cast weighted
  have zero : ((i:ℤ)-j)*((A:ℤ)-C)=0 := by linear_combination w-(j:ℤ)*t
  have ij : (i:ℤ)≠j := by exact_mod_cast distinct
  have ac : A=C := by exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ij)))
  change a%M=c%M at ac
  exact ⟨ac,by omega⟩

/-- Every nontrivial positive-deficit row forces both heightwise residues,
without thinning either prime cohort. The word scale is enlarged uniformly. -/
theorem hard_packed_collision {M X Y a b c d wa wb wc wd : ℕ}
    (hm : 0<M) (hx : 24≤X) (hy : 12≤Y)
    (active : Y+1≤IndexTwelve.labels X+IndexTwelve.labels Y)
    (hard : 0<IndexTwelve.required X Y)
    (eq : pack M (color X) a wa+pack M (color Y) b wb=
      pack M (color X) c wc+pack M (color Y) d wd) :
    wa+wb=wc+wd ∧ a%M=c%M ∧ b%M=d%M := by
  have cx : color X<4 := Nat.mod_lt _ (by decide)
  have cy : color Y<4 := Nat.mod_lt _ (by decide)
  have limpos : 0<limit M := by unfold limit; positivity
  have re (p q u v : ℕ) : pack M (color X) p u+pack M (color Y) q v=
      (2*limit M)*(u+v)+(tag M (color X) p+tag M (color Y) q) := by unfold pack; ring
  rw [re a b wa wb,re c d wc wd] at eq
  have ab := Nat.add_lt_add (tag_lt (p:=a) hm cx) (tag_lt (p:=b) hm cy)
  have cd := Nat.add_lt_add (tag_lt (p:=c) hm cx) (tag_lt (p:=d) hm cy)
  obtain ⟨orig,tags⟩ := split (by omega : 0<2*limit M) (by omega) (by omega) eq
  exact ⟨orig,decode_tags hm (hard_colors hx hy active hard) tags⟩

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.hard_colors
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.tag_lt
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.pack_bounds
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.decode_tags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.hard_packed_collision
