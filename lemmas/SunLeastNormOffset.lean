prelude
import lemmas.SunGapPrimes
import lemmas.SunBaseNineCrt
import lemmas.SunPrimitiveOffsetSharp

namespace SunLeastNormOffset
open PrimitiveSelector SunPrimitiveOffsetBound SunPrimitiveOffsetSharp

open SunGapPrimes

private noncomputable def aux (L i : Nat) : Nat × Nat :=
  ((primeAt L i)^2,primeAt L i-(i+1))

private def base (x y : Nat) : Nat × Nat := (8,x^2+y^2)

private noncomputable def rows (L x y : Nat) : List (Nat × Nat) :=
  base x y :: (List.range L).map (aux L)

private theorem coprime (L x y : Nat) :
    ((rows L x y).map Prod.fst).Pairwise Nat.Coprime := by
  change (8::((List.range L).map (aux L)).map Prod.fst).Pairwise Nat.Coprime
  rw [List.map_map]
  apply List.pairwise_cons.mpr
  constructor
  · intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact (coprimeEight L i).symm.pow_right 2
  · apply List.pairwise_map.mpr
    apply (@List.nodup_range L).imp
    intro i j h
    exact ((coprimeDistinct L h).pow_left 2).pow_right 2

private theorem allRows (L x y : Nat) (P : Nat × Nat → Prop)
    (hb : P (base x y)) (ha : ∀ i, i<L→P (aux L i)) : ∀ r∈rows L x y, P r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|mem
  · exact hb
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ha i (List.mem_range.mp hi)

private theorem coords (L i : Nat) (_hi : i<L) :
    ∃ x y : Int, (((aux L i).1:Int)) ∣ (((aux L i).2:Int)) - ((0:Nat)+x^2+y^2) := by
  have lim := large L i
  have h4 := four L i
  apply SunBaseNine.prime_power_target_roots (k:=1) (prime L i) (by omega)
  change (primeAt L i-(i+1))%primeAt L i ≠ 0%primeAt L i
  rw [Nat.mod_eq_of_lt (by omega : primeAt L i-(i+1)<primeAt L i),Nat.zero_mod]
  omega

/-- Arbitrarily large binary norms starting a run of L consecutive
nonnorms, with prescribed base norm residue modulo eight. -/
theorem gap_after_norm (L x₀ y₀ B : Nat) :
    ∃ x y : Nat, B≤x ∧ (x^2+y^2)%8=(x₀^2+y₀^2)%8 ∧
      ∀ i, i<L → ∀ a b : Nat, x^2+y^2+(i+1)≠a^2+b^2 := by
  have pos := allRows L x₀ y₀ (fun r => 0<r.1) (show 0<8 by decide)
    (fun i _ => Nat.pow_pos (Nat.zero_lt_of_lt (prime L i).1))
  have roots := allRows L x₀ y₀
    (fun r => ∃ x y : Int, (r.1:Int) ∣ (r.2:Int)-((0:Nat)+x^2+y^2))
    (SunBaseNine.represented_target_roots (x:=x₀) (y:=y₀) (by simp [base])) (coords L)
  let P := ((rows L x₀ y₀).map Prod.fst).prod
  let E := B+P+3
  have growth := Nat.lt_pow_self (a:=2) (n:=E) (by decide)
  obtain ⟨x,y,hx,_,_,_,_,sat⟩ := SunBaseNine.realize_targets (T:=0) (E:=E)
    (rows L x₀ y₀) pos (coprime L x₀ y₀) roots (by change P<2^E; dsimp [E] at *; omega)
    (by dsimp [E]; omega) (Nat.zero_le _)
  have baseRow := sat (base x₀ y₀) List.mem_cons_self
  change (0+x^2+y^2)%8=(x₀^2+y₀^2)%8 at baseRow
  rw [Nat.zero_add] at baseRow
  refine ⟨x,y,by dsimp [E] at *; omega,baseRow,?_⟩
  intro i hi a b
  have row := sat (aux L i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  change (0+x^2+y^2)%(primeAt L i)^2=(primeAt L i-(i+1))%(primeAt L i)^2 at row
  have grow := large L i
  have shift : (x^2+y^2+(i+1))%(primeAt L i)^2=primeAt L i%(primeAt L i)^2 := by
    obtain ⟨e,f,h⟩ := Nat.mod_eq_mod_iff.mp row
    exact Nat.mod_eq_mod_iff.mpr ⟨e,f,by omega⟩
  exact obstructs (prime L i) (four L i) shift a b

private theorem power_class {a : Nat} (h : a%8=1) (e : Nat) : a^e%8=1 := by
  rw [Nat.pow_mod,h,Nat.one_pow]

private theorem offset_class {T : Nat} (hT : PrimitiveOffset T) : T%8=2 ∨ T%8=5 := by
  obtain ⟨b,d,h|h|h⟩ := hT
  all_goals subst T
  all_goals have A := power_class (a:=9) (by decide) b
  all_goals have D := power_class (a:=25) (by decide) d
  all_goals omega

private theorem make_repr {T : Nat} (hT : PrimitiveOffset T) (x y : Nat) :
    Represented (T+x^2+y^2) := by
  obtain ⟨b,d,h⟩ := hT
  have A : (3^b)^2=9^b := by rw [←Nat.pow_mul,Nat.mul_comm b 2,Nat.pow_mul]
  have D : (5^d)^2=25^d := by rw [←Nat.pow_mul,Nat.mul_comm d 2,Nat.pow_mul]
  rcases h with h|h|h <;> subst T
  · refine ⟨0,b,0,d,x,y,?_⟩; simp [A,D]
  · refine ⟨1,b,0,d,x,y,?_⟩; simp [Nat.mul_pow,A,D]
  · refine ⟨0,b,1,d,x,y,?_⟩; simp [Nat.mul_pow,A,D]

/-- Each primitive offset T is realized as the exact least successful offset
at arbitrarily large represented inputs in the seven-mod-eight stratum.
Every smaller nonnegative integer offset fails, including those outside the
primitive set. -/
theorem prescribed_least_offset {T : Nat} (hT : PrimitiveOffset T) (B : Nat) :
    ∃ n : Nat, B<n ∧ n%8=7 ∧ Represented n ∧ T≤n ∧
      (∃ x y : Nat, n-T=x^2+y^2) ∧
      (∀ S : Nat, S<T → ∀ a b : Nat, n-S≠a^2+b^2) := by
  have seed : ∃ x₀ y₀ : Nat, (T+x₀^2+y₀^2)%8=7 := by
    rcases offset_class hT with h|h
    · exact ⟨1,2,by change (T+1+4)%8=7; omega⟩
    · exact ⟨1,1,by change (T+1+1)%8=7; omega⟩
  obtain ⟨x₀,y₀,s₀⟩ := seed
  obtain ⟨x,y,hx,h8,fail⟩ := gap_after_norm T x₀ y₀ (B+1)
  have bigx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  refine ⟨T+x^2+y^2,by omega,by omega,make_repr hT x y,by omega,
    ⟨x,y,by omega⟩,?_⟩
  intro S hS a b
  have eq : T+x^2+y^2-S=x^2+y^2+(T-S-1+1) := by omega
  rw [eq]
  exact fail (T-S-1) (by omega) a b

#print axioms gap_after_norm
#print axioms prescribed_least_offset
end SunLeastNormOffset
