"""Build untrusted proof witnesses for the kernel-checked order-59 reflection."""
from pathlib import Path
from functools import lru_cache
from check_59 import partitions, row_possible

def allowed(a,b,self_,x):
    y=a*x//b
    return (x <= b-int(self_) and a*x%b == 0 and
            (x<=1 or b%a==0) and (y<=1 or a%b==0) and
            (not self_ or a%2==0 or x in (0,2)))

def options(a):
    return [(b,x,x*(a*x//b)) for b in range(3,a+1) for x in range(1,9)
            if allowed(a,b,False,x)]

def witnesses(a):
    opts=options(a)
    @lru_cache(None)
    def active(hi,budget,d,m):
        if d==0:
            return {()} if m==0 else set()
        tails=set()
        for size,x,mom in opts:
            if size<=min(hi,budget) and x<=d and mom<=m:
                tails.update((size,)+t for t in active(size,budget-size,d-x,m-mom))
        return tails
    supports=set()
    for x in range(9):
        if allowed(a,a,True,x) and x*x<=a+5:
            supports.update(active(a,59-a,8-x,a+5-x*x))
    catalog={}
    for s in supports:
        for extra in partitions(59-a-sum(s),a):
            case=(a,)+tuple(sorted(s+extra,reverse=True))
            if case not in catalog:
                catalog[case]=next(i for i in range(len(case)) if not row_possible(case,i))
    return opts,sorted(supports),sorted(catalog.items())

def array(items):
    return '['+','.join(items)+']'
def vector(items):
    return array(map(str,items))

def slice_decls(a):
    opts,supports,catalog=witnesses(a)
    return [
        f'private def o{a} : List Move := '+array('⟨%d,%d,%d⟩'%p for p in opts),
        f'private def s{a} : List (List Nat) := '+array(map(vector,supports)),
        f'private def c{a} : Cert := '+array('('+vector(case)+','+str(i)+')' for case,i in catalog),
        f'private theorem moves_{a} : moves {a}=o{a} := by decide',
        f'private theorem supports_{a} : positiveCover {a} o{a} s{a}=true := by decide',
        f'private theorem covered_{a} : fullCover {a} s{a} c{a}=true := by decide',
        f'private theorem ruled_{a} : refused c{a}=true := by decide',
        f'theorem case{a} : testLargest {a}=true :=',
        f'  verified {a} (by decide) o{a} s{a} c{a} moves_{a} supports_{a} covered_{a} ruled_{a}\n',
    ]
def module(name,sizes):
    out=['import Fill59',f'namespace Ramsey552.{name}','open Rows59 Active59 Fill59',
         'set_option maxRecDepth 32768','set_option maxHeartbeats 2000000','']
    for a in sizes:
        out+=slice_decls(a)
    out += [f'#print axioms case{sizes[0]}',f'end Ramsey552.{name}']
    Path(name+'.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':
    groups={'LowA':[4,5,6,7,8], 'LowB':[9,10,11], 'Twelve':[12], 'MidA':[13,14,15,16],
            'MidB':[17,18,19,20], 'MidC':[21,22,23,24], 'MidD':list(range(25,32)),
            'UpperA':list(range(32,40)), 'UpperB':list(range(40,47))}
    for key,sizes in groups.items():module('Slices59'+key,sizes)
