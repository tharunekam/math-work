from pathlib import Path
from functools import cache
import json,gzip,sys
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('sibling',type=Path)
parser.add_argument('checkout',type=Path)
parser.add_argument('plans',type=Path)
parser.add_argument('output',type=Path)
parser.add_argument('--chunk-size',type=int,default=50)
parser.add_argument('--factor-oracle',type=Path)
args=parser.parse_args()
base=args.plans
pre=args.sibling.read_text().splitlines(True)
R=args.checkout / 'research/math-fleet/workers/w20/runs/20261204-erdos1052-force383'
oracle=(R/'mathematics/LeanCompositeOracle.lean').read_text()
oracle=oracle[oracle.index('namespace W20CompositeOracle'):].replace('W20CompositeOracle','Force127Oracle')
if args.factor_oracle:
 oracle=args.factor_oracle.read_text()
out=[''.join(pre[:1]),'''\n/-!
# The forced least prime for the Erdős 1052 balance

This proves H1 of @RobVanProd’s reduction `95188`. The successor forest,
reserved-prime bounds and kernel-checked search semantics are from W20's
canonical force383 proof for the sibling H2. The modular compositeness test
adapts W20's LeanCompositeOracle. The two initial states, their terminal
certificates, and the deduction of H1 are specific to the present proof.
-/\n\n''']
if args.factor_oracle:
 out[1]=out[1].replace("The modular compositeness test\nadapts W20's LeanCompositeOracle.", "A table proposes divisors, checked\nby W20's proper-factor predicate.")
def emit(a,b):out.append(''.join(pre[a-1:b]))
emit(17,2844);emit(2884,3099);emit(3313,3526);emit(3890,3985);emit(3986,4063)
out.append('\nend FleetInitialSupport\n\nend\n\n')
out.append(oracle)
out.append(r"""
namespace Force127
open FleetCertificate
open Force127Oracle
private def next := eagerChildrenWith (childrenCombinedFast isComposite)
private def leaf := leafOKLinearDirect isComposite
private theorem small : smallPureCheck isComposite = true := by decide +kernel
private theorem leafSound (s : State) (h : leaf s = true) : ¬ Counterexample s :=
  leafOKLinearDirect_sound isComposite (@isComposite_sound) small s h
private theorem nextSound (s : State) (cs : List State)
    (h : next s = some cs) (w : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : next s = children isComposite s :=
    (eagerChildrenWith_eq (childrenCombinedFast isComposite) s).trans (childrenCombinedFast_eq isComposite s)
  exact children_sound isComposite (@isComposite_sound) s cs (eq.symm.trans h) w
private theorem plan (code : List ℕ) (s : State)
    (h : checkPlan leaf leaf next code [s] = true) : ¬ Counterexample s :=
  checkPlan_sound Counterexample leaf leaf next leafSound leafSound nextSound code [s] h s (by simp)
private theorem step (s : State) (cs : List State) (h : next s = some cs)
    (all : ∀ t ∈ cs, ¬ Counterexample t) : ¬ Counterexample s := by
  intro bad
  obtain ⟨t, mem, w⟩ := nextSound s cs h bad
  exact all t mem w
private theorem cons {x : State} {xs : List State} (h : ¬ Counterexample x)
    (rest : ∀ y ∈ xs, ¬ Counterexample y) : ∀ y ∈ x :: xs, ¬ Counterexample y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact h
  · exact rest y mem
""")
if not args.factor_oracle:
 out[-1]=out[-1].replace("(eq.symm.trans h)", "(eq ▸ h)")
budget=args.chunk_size
def state(s):
 ps,v,n=s
 return '⟨['+','.join(map(str,ps))+f'],{v},{n}⟩'
for label,tag in [('with107','b'),('no107','a')]:
 rows=json.loads(gzip.decompress((base/(label+'.plan.json.gz')).read_bytes()));assert not rows['open']
 rows=rows['states']
 @cache
 def ops(i):
  kids=rows[i]['kids'];return [0] if kids is None else [2+len(kids)]+sum((ops(k) for k in kids),[])
 def rec(i):
  code=ops(i); ch=rows[i]['kids']
  if len(code)>budget:
   for j in ch:rec(j)
  st=state(rows[i]['s']);nm=f'{tag}{i}'
  out.append(f'\nprivate def s{nm} : State := {st}\n')
  out.append(f'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 2000000 in\nprivate theorem c{nm} : ¬ Counterexample s{nm} :=\n')
  if len(code)<=budget:
   out.append('  plan ['+','.join(map(str,code))+f'] s{nm} (by decide +kernel)\n')
  else:
   kn='['+','.join(f's{tag}{k}' for k in ch)+']'
   tail='(by simp)'
   for k in reversed(ch):tail=f'(cons c{tag}{k} {tail})'
   out.append(f'  step s{nm} {kn} (by decide +kernel) {tail}\n')
 rec(0)
 out.append(f'theorem {label} : ¬ Counterexample {state(rows[0]["s"])} := c{tag}0\n')
out.append('end Force127\n\n')
out.append(Path(__file__).with_name('bridge.inc').read_text())
target='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1'
ns='OMA.R_'+target.rsplit('.',1)[0].replace('.','_')+'.H1'
out.append(f'\ntheorem OMA.solution : {ns} :=\n  Force127.solution_of_exclusions Force127.no107 Force127.with107\n')
src=''.join(out);args.output.mkdir(parents=True,exist_ok=True);(args.output/(target+'.lean')).write_text(src)
print(len(src.encode()),src.count('private theorem c'),src[:650])
