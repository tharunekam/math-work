"""Prove that the 41-million-bit factorial in the global inverse certificate is the full divisor interval."""
import argparse,json,math
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument("out",type=Path);args=p.parse_args();out=args.out
leaf_exp=13
last_exp=21
def multiply(lo,hi):
    if hi-lo<=48:return math.prod(range(lo,hi))
    mid=(lo+hi)//2
    return multiply(lo,mid)*multiply(mid,hi)
footer="\nend SunA154258.FactorialRelation\n"
def header(modules):
    return "module\nprelude\n"+"".join("public import "+n+"\n" for n in modules)+"@[expose] public section\nnamespace SunA154258.FactorialRelation\nopen SunA154258.BatchTrial\nset_option maxRecDepth 32000\nset_option maxHeartbeats 64000000\n"
def begin(e,i):return 2+i*(1<<e)
def module(e,i):return f"SunFactorTree{e}N{i:03d}"
def value(e,i):return f"n{e}_{i}"
def proof(e,i):return f"product{e}_{i}"
order=[]
for e in range(leaf_exp,last_exp+1):
    for i in range(1<<(last_exp-e)):
        k=begin(e,i);name=module(e,i)
        if e==leaf_exp:
            z=multiply(k,k+(1<<e))
            s=header(['BatchTrial'])+f'def {value(e,i)} : Nat := 0x{z:x}\n\ntheorem {proof(e,i)} : interval {k} {e} = {value(e,i)} := by decide +kernel\n'
        else:
            a,b=2*i,2*i+1
            s=header([module(e-1,a),module(e-1,b)])
            s+=f'def {value(e,i)} : Nat := {value(e-1,a)}*{value(e-1,b)}\n\ntheorem {proof(e,i)} : interval {k} {e} = {value(e,i)} := by\n  change interval {k} {e-1} * interval {begin(e-1,b)} {e-1} = {value(e-1,a)} * {value(e-1,b)}\n  rw [{proof(e-1,a)}, {proof(e-1,b)}]\n'
        (out/(name+'.lean')).write_text(s+footer)
        order.append(name)
name='SunGlobalFactorialRelation'
s=header([module(last_exp,0),'SunGlobalFactorial'])
s+=f'''theorem factorial_value : interval 2 {last_exp} = SunA154258.GlobalMenuTrial.numberFactorial := by
  exact {proof(last_exp,0)}.trans (by decide +kernel)

#print axioms factorial_value
'''
(out/(name+'.lean')).write_text(s+footer)
(out/'global-factorial-plan.json').write_text(json.dumps(dict(order=order,terminal=name,leaf_exponent=leaf_exp,leaves=1<<(last_exp-leaf_exp)),indent=2)+'\n')
print('Generated',len(order),'interval modules')
