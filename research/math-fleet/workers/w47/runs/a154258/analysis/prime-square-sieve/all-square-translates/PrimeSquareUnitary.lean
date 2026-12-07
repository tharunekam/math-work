module
prelude
public import PrimeSquareGap

@[expose] public section
namespace SunA154258.PrimeSquareUnitary
open PrimeSquareGap

/-- The old shifted value divides the new one with a nontrivial cofactor.
The cofactor is one modulo the guard and is coprime to it. -/
def Step (guardProduct priorValue nextValue : Nat) : Prop :=
  ∃ t, 1<t ∧ nextValue=priorValue*t ∧ t.Coprime guardProduct ∧ ∃ z, t=guardProduct*z+1

theorem factor_increment (G H delta b : Nat) (positive : 0<delta)
    (period : (G*H)*H ∣ delta) (base : b∣H) :
    Step (G*H) b (b+delta) := by
  obtain ⟨k,dk⟩ := period
  obtain ⟨j,hj⟩ := base
  let t := (G*H)*(j*k)+1
  have mul : b*((G*H)*(j*k))=delta := calc
    b*((G*H)*(j*k)) = ((G*H)*(b*j))*k := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ = delta := by rw [← hj, ← dk]
  have eq : b+delta=b*t := by
    dsimp [t]
    rw [Nat.mul_add,Nat.mul_one,mul]
    exact Nat.add_comm _ _
  have gt : 1<t := by
    by_cases h : 1<t
    · exact h
    · have le := Nat.mul_le_mul_left b (show t≤1 by omega)
      rw [Nat.mul_one,←eq] at le
      omega
  have co : t.Coprime (G*H) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d dt dw
    have divides : d∣(G*H)*(j*k) := Nat.dvd_mul_right_of_dvd dw _
    have one : d∣1 := (Nat.dvd_add_iff_right divides).mpr dt
    exact Nat.eq_one_of_dvd_one one
  exact ⟨t,gt,eq,co,j*k,rfl⟩

/-- Every larger root in a single explicit progression preserves every divisor of H
with a cofactor coprime to the entire previous product and the chosen guard. -/
theorem lift_progression (a G H M m : Nat) (grow : a<m)
    (cong : m%(M*((G*H)*H))=a%(M*((G*H)*H))) :
    m%M=a%M ∧ ∀ b, b∣H → Step (G*H) b (b+(m*m-a*a)) := by
  let Q := M*((G*H)*H)
  have left : M∣Q := Nat.dvd_mul_right _ _
  have right : (G*H)*H∣Q := Nat.dvd_mul_left _ _
  have same : m%Q=a%Q := cong
  have descend : m%M=a%M := by
    rw [← Nat.mod_mod_of_dvd m left, ← Nat.mod_mod_of_dvd a left, same]
  have sq : (m*m)%Q=(a*a)%Q := by
    rw [Nat.mul_mod m m,Nat.mul_mod a a,same]
  have dv : Q∣m*m-a*a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sq)
  have gt := Nat.mul_self_lt_mul_self grow
  exact ⟨descend,fun b hb => factor_increment G H _ b (by omega) (Nat.dvd_trans right dv) hb⟩

/-- The same prime root extends every positive and negative offset simultaneously. -/
theorem two_sided (ap : ∀ (q a L : Nat), q≠0 → a.Coprime q →
    ∃ p, L<p ∧ Prime p ∧ p%q=a%q) (a L G M X : Nat)
    (prime : Prime a) (wide : L+2<a) (gpos : 0<G) (mpos : 0<M)
    (ag : a.Coprime G) (am : a.Coprime M) :
    ∃ m, X<m ∧ a<m ∧ Prime m ∧ m%M=a%M ∧ ∀ d, 0<d → d≤L →
      Step (G*modulus a L) (a*a-d) (m*m-d) ∧ Step (G*modulus a L) (a*a+d) (m*m+d) := by
  let H:=modulus a L
  obtain ⟨hpos,ac,factors⟩ := modulus_spec a L prime wide
  let Q:=M*((G*H)*H)
  have qpos : 0<Q := Nat.mul_pos mpos (Nat.mul_pos (Nat.mul_pos gpos hpos) hpos)
  have unit : a.Coprime Q := am.mul_right ((ag.mul_right ac).mul_right ac)
  obtain ⟨m,large,hp,cong⟩ := ap Q a (X+a) (by omega) unit
  have grow : a<m := by omega
  obtain ⟨res,lift⟩ := lift_progression a G H M m grow cong
  refine ⟨m,by omega,grow,hp,res,?_⟩
  intro d hd small
  obtain ⟨l,r⟩ := factors d hd small
  have grow_sq:=Nat.mul_self_lt_mul_self grow
  have base:=Nat.le_mul_of_pos_right a (show 0<a by omega)
  have lo : a*a-d+(m*m-a*a)=m*m-d := by omega
  have hi : a*a+d+(m*m-a*a)=m*m+d := by omega
  exact ⟨lo ▸ lift _ l, hi ▸ lift _ r⟩

/-- A prime larger than the length of the window can divide only one of its values. -/
theorem distinct_positions {C L q x y : Nat} (bound : 2*L<q) (lo : C-L≤x)
    (hi : y≤C+L) (order : x<y) (left : q∣x) (right : q∣y) : False := by
  have div := Nat.dvd_sub right left
  have one := Nat.le_of_dvd (show 0<y-x by omega) div
  omega

#print axioms factor_increment
#print axioms lift_progression
#print axioms two_sided
#print axioms distinct_positions
end SunA154258.PrimeSquareUnitary
