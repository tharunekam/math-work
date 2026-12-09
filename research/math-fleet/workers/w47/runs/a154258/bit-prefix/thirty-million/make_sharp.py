"""Generate the small-divisor certificate for the worst input's 28 × 15 candidate index table."""
from math import isqrt
from pathlib import Path
from public_modules import public_source

HEAD = """import TranslatedCore
namespace A154258.SegmentedPrimeCover.Sharp
open A154258.Bits
abbrev f (n : Nat) : Nat := (Core.fibPair n).1
"""
MONOTONICITY = """private theorem next_fib (n : Nat) : f n ≤ f (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (Core.fibPair n).2 ≤ (Core.fibPair n).1+(Core.fibPair n).2
    omega

private theorem fib_mono_core {a b : Nat} (ha : a ≤ b) : f a ≤ f b := by
  induction ha with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (next_fib _)
"""

LOWER_BOUND = """theorem least_shift_at_17582216 (p s t : Nat) (prime : ∀ a b, a*b=p → a=1 ∨ b=1)
    (hs : 1<s) (ht : 1<t)
    (eq : p+(Core.fibPair s).1+(Core.fibPair t).1^2=17582216) :
    196443 ≤ (Core.fibPair s).1+(Core.fibPair t).1^2 := by
  change p+f s+(f t)^2=17582216 at eq
  change 196443 ≤ f s+(f t)^2
  by_cases small : f s+(f t)^2 < 196443
  · have s28 : s<28 := by
      by_cases big : 28≤s
      · have ge := fib_mono_core big
        rw [show f 28 = 317811 by decide +kernel] at ge
        omega
      · omega
    have t15 : t<15 := by
      by_cases big : 15≤t
      · have ge := Nat.pow_le_pow_left (fib_mono_core big) 2
        rw [show (f 15)^2=372100 by decide +kernel] at ge
        omega
      · omega
    let d := divisors[15*s+t]?.getD 0
    obtain ⟨hd,hp,hm⟩ := proper_divisor ⟨s,s28⟩ ⟨t,t15⟩ hs ht small
    have diff : 17582216-(f s+(f t)^2)=p := by omega
    change 1<d at hd
    change d<17582216-(f s+(f t)^2) at hp
    change (17582216-(f s+(f t)^2))%d=0 at hm
    rw [diff] at hp hm
    obtain ⟨k,factor⟩ := Nat.dvd_of_mod_eq_zero hm
    rcases prime d k factor.symm with one | one
    · omega
    · rw [one,Nat.mul_one] at factor
      omega
  · omega

"""

ATTAINMENT = """theorem attained_prime_17385773 : ∀ a b : Nat, a*b=17385773 → a=1 ∨ b=1 := by
  exact unit_factors (origin := 17307552) (j := 78221) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) B17504001.prime_bits (by decide +kernel)

theorem attained_17582216 : CoreBounded 196443 17582216 := by
  refine ⟨17385773,27,5,by decide +kernel,attained_prime_17385773,?_⟩
  decide +kernel

"""

if __name__=='__main__':
    import argparse
    opts=argparse.ArgumentParser()
    opts.add_argument('output',type=Path)
    targets=opts.add_mutually_exclusive_group()
    targets.add_argument('--short-extremum', action='store_true', help='Check the earlier optimal shift at n=3527890.')
    targets.add_argument('--middle-extremum', action='store_true', help='Check the first input requiring shift 188497.')
    args=opts.parse_args()
    point, budget = (3527890,121397) if args.short_extremum else (17582216,196443)
    stem = 'Short' if args.short_extremum else 'Sharp'
    if args.middle_extremum:
        point,budget,stem = 10364108,188497,'Middle'
    out=args.output
    out.mkdir(exist_ok=True,parents=True)
    fib=[0,1]
    for i in range(28):
        fib.append(fib[-1]+fib[-2])
    divisors=[]
    for s in range(28):
        for t in range(15):
            offset=fib[s]+fib[t]**2
            q=point-offset
            d=next((d for d in range(2,isqrt(q)+1) if q%d==0),0) if s>=2 and t>=2 and offset<budget else 0
            if s>=2 and t>=2 and offset<budget:
                assert 1<d<q
            divisors.append(d)
    prop="""def proper (s t : Nat) : Prop :=
  2 ≤ s → 2 ≤ t → f s+(f t)^2 < 196443 →
  let q := 17582216-(f s+(f t)^2)
  let d := divisors[15*s+t]?.getD 0
  1 < d ∧ d < q ∧ q%d=0
instance (s t : Nat) : Decidable (proper s t) := by unfold proper; infer_instance
"""
    sources={'SharpTable':HEAD+'def divisors : Array Nat := #'+str(divisors)+'\n'+prop+'end A154258.SegmentedPrimeCover.Sharp\n'}
    for a in range(0,28,2):
        rows=''.join(f'theorem row{s} (t : Fin 15) : proper {s} t.val := (by decide +kernel : ∀ x : Fin 15, proper {s} x.val) t\n' for s in range(a,a+2))
        sources[f'SharpRows{a:02}']='import SharpTable\nnamespace A154258.SegmentedPrimeCover.Sharp\n'+rows+'end A154258.SegmentedPrimeCover.Sharp\n'
    leaf=''.join(f'  | {s},_ => exact row{s} t\n' for s in range(28))
    proof='theorem proper_divisor (s : Fin 28) (t : Fin 15) : proper s.val t.val := by\n  obtain ⟨k,lt⟩ := s\n  match k,lt with\n'+leaf+'  | m+28,h => omega\n'
    sources['SharpLower']=''.join(f'import SharpRows{a:02}\n' for a in range(0,28,2))+'namespace A154258.SegmentedPrimeCover.Sharp\nopen A154258.Bits\n'+proof+MONOTONICITY+LOWER_BOUND+'#print axioms least_shift_at_17582216\nend A154258.SegmentedPrimeCover.Sharp\n'
    sources['SharpWitness']='import Checked17504001\nimport TranslatedCore\nnamespace A154258.SegmentedPrimeCover\n'+ATTAINMENT+'#print axioms attained_prime_17385773\n#print axioms attained_17582216\nend A154258.SegmentedPrimeCover\n'
    if stem != 'Sharp':
        del sources['SharpWitness']
    for name,source in sources.items():
        if stem != 'Sharp':
            source=source.replace('Sharp',stem).replace('17582216',str(point)).replace('196443',str(budget))
            name=name.replace('Sharp',stem)
        (out/(name+'.lean')).write_bytes(public_source(source).encode('utf-8'))
