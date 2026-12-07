from pathlib import Path
import json
p=Path(__file__).resolve().parent
c=[0,-8,-16,0,10,-16,0,-26,-16]
def cap(n):
 u=5*n*(n-1)*(n-2)+8*n+c[n%9]
 assert u%54==0
 return u//54
def bound(r):
 a=12+r
 return [cap(a),5*a*a-10*a+6,90*(a-1),540]
def remainder(r):
 n=12+r
 f=lambda n:(n+1)*cap(n)-(n-2)*cap(n+1)
 return [f(n),f(n+18)-f(n)]
def gap(r):
 a,b=remainder(r)
 return [9+r-a,18-b]
def table(name,rows,fallback):
 s='def '+name+' : Nat → '+('Poly' if isinstance(rows[0],list) else 'Nat')+'\n'
 for i,row in enumerate(rows):s+='  | '+str(i)+' => '+str(row)+'\n'
 return s+'  | _ => '+fallback+'\n\n'
s='''prelude
import FleetHelpers.SignedPolynomials

namespace FleetHelpers.SignedSeries
open FleetHelpers.SignedPolynomials

/-! The rounded three-deletion recurrence above order twelve. Polynomials use
ascending powers. The index n is 12+18t+r. -/

'''
s+=table('budget',[bound(r) for r in range(19)],'[]')
s+=table('remainder',[remainder(r) for r in range(18)],'[]')
s+=table('gap',[gap(r) for r in range(18)],'[]')
s+=table('correction',[10-c[(12+r)%9] for r in range(18)],'0')
s+='''private theorem table_check (r : Nat) (hr : r < 18) :
    times [13+r,18] (budget r) = plus (times [10+r,18] (budget (r+1))) (remainder r) ∧
    plus (remainder r) (plus [1] (gap r)) = [10+r,18] ∧
    plus (scale 54 (budget r)) [correction r] =
      plus (scale 5 (times [12+r,18] (times [11+r,18] [10+r,18])))
        (plus (scale 8 [12+r,18]) [10]) := by
'''
s+='  have h : '+' ∨ '.join('r = '+str(i) for i in range(18))+' := by omega\n'
s+='  rcases h with '+' | '.join('h' for i in range(18))+' <;> subst r <;> decide +kernel\n\n'
s+='''theorem step (t r : Nat) (hr : r < 18) :
    (13+18*t+r) * ev t (budget r) = (10+18*t+r) * ev t (budget (r+1)) + ev t (remainder r) ∧
    ev t (remainder r) < 10+18*t+r := by
  obtain ⟨a,b,_⟩ := table_check r hr
  have A := congrArg (ev t) a
  have B := congrArg (ev t) b
  simp only [ev_plus, ev_times, ev, Nat.mul_zero, Nat.add_zero] at A B
  have key (u : Nat) : u+r+t*18 = u+18*t+r := by omega
  rw [key, key] at A
  constructor
  · exact A
  · omega

theorem boundary (t : Nat) : ev t (budget 18) = ev (t+1) (budget 0) := by
  have cert : budget 18 = shift (budget 0) := by decide +kernel
  rw [cert, ev_shift]

/-- The exact cubic budget, with a periodic correction between zero and 36. -/
theorem cubic (t r : Nat) (hr : r < 18) :
    54 * ev t (budget r) + correction r =
      5 * ((12+18*t+r) * ((11+18*t+r)*(10+18*t+r))) + 8*(12+18*t+r)+10 := by
  have A := congrArg (ev t) (table_check r hr).2.2
  simp only [ev_plus, ev_times, ev_scale, ev, Nat.mul_zero, Nat.add_zero] at A
  have key (u : Nat) : u+r+t*18 = u+18*t+r := by omega
  rw [key, key, key] at A
  omega

theorem ceiling (u : Nat → Nat) (initial : u 12 ≤ 124)
    (advance : ∀ n : Nat, 12 ≤ n → (n-2) * u (n+1) ≤ (n+1)*u n)
    (t r : Nat) (hr : r < 18) : u (12+18*t+r) ≤ ev t (budget r) := by
  have block (k : Nat) (base : u (12+18*k) ≤ ev k (budget 0)) :
      ∀ j : Nat, j ≤ 18 → u (12+18*k+j) ≤ ev k (budget j) := by
    intro j
    induction j with
    | zero => intro _; exact base
    | succ j ih =>
      intro hj
      have jsmall : j < 18 := by omega
      have ⟨a,b⟩ := step k j jsmall
      have p := advance (12+18*k+j) (by omega)
      rw [show 12+18*k+j-2 = 10+18*k+j by omega,
        show 12+18*k+j+1 = 13+18*k+j by omega] at p
      have h := Nat.mul_le_mul_left (13+18*k+j) (ih (by omega))
      have q := Nat.le_trans p h
      rw [a] at q
      have e : (10+18*k+j)*u (13+18*k+j) < (10+18*k+j) * (ev k (budget (j+1)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [show 12+18*k+(j+1) = 13+18*k+j by omega]
      by_cases bad : ev k (budget (j+1)) + 1 ≤ u (13+18*k+j)
      · have opposite := Nat.mul_le_mul_left (10+18*k+j) bad
        omega
      · omega
  have blocks : ∀ k : Nat, u (12+18*k) ≤ ev k (budget 0) := by
    intro k
    induction k with
    | zero => exact initial
    | succ k ih =>
      have prev := block k ih 18 (by decide)
      rw [boundary] at prev
      rw [show 12+18*(k+1) = 12+18*k+18 by omega]
      exact prev
  exact block t (blocks t) r (by omega)

#print axioms ceiling
#print axioms cubic
end FleetHelpers.SignedSeries
'''
(p/'src/FleetHelpers/SignedSeries.lean').write_text(s)
b=124
for n in range(12,100001):
 if n>12:b=(n*b)//(n-3)
 assert b==cap(n)
(p/'native.json').write_text(json.dumps({'orders_verified':99989,'initial':124,'final_order':100000,'final_bound':b,'corrections_by_n_mod_9':c,'residues':[[r,bound(r),remainder(r),gap(r)] for r in range(18)]},indent=2)+'\n')
