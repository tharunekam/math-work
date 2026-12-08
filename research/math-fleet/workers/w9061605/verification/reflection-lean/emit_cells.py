"""Emit native Lean proofs for the reflection certificate in independently compilable units."""
import argparse
import json
import lzma
import math
from pathlib import Path

TICKS = 23040
LIMIT = 64

def pack(nums):
    assert len(nums) == 11 and all(0 <= x < 65536 for x in nums)
    return sum(x << (16*j) for j, x in enumerate(nums))

def vector(nums):
    return '![' + ','.join(map(str, nums)) + ']'

def visit_root(data, root, out):
    groups = data['groups']
    points = [tuple(data['vertices'][i]) for i in data['simplices'][root]]
    records = iter(data['trees'][root])
    halves = data['half_bank']
    point_cache = {}
    def lift(point):
        if point not in point_cache:
            w = [0]*11
            for n,g in zip(point,groups):
                denom = sum(point)*len(g)
                assert TICKS*n % denom == 0
                for i in g: w[i] = TICKS*n // denom
            point_cache[point] = pack(w)
        return point_cache[point]
    def descend(cell):
        line = next(records)
        packed = tuple(map(lift,cell))
        if isinstance(line,list):
            selectors=[]
            for p,idx in zip(cell,line):
                den=12*sum(p)
                assert all((x*TICKS)%den==0 for x in halves[idx])
                selectors.append(pack([x*TICKS//den for x in halves[idx]]))
            return (packed,1,tuple(selectors))
        a,b=divmod(-1-line,7)
        A,B=sum(cell[a]),sum(cell[b]); raw=[B*x+A*y for x,y in zip(cell[a],cell[b])]; g=math.gcd(*raw)
        mid=tuple(x//g for x in raw); c=list(cell);c[b]=mid;left=descend(c); c=list(cell);c[a]=mid;right=descend(c)
        return (packed,left[1]+right[1],(a,b,lift(mid),left,right))
    top=descend(points)
    assert next(records, None) is None
    unit=0
    modules=[]
    prefix='ReflectionRoot%02d'%root
    opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    namespace='namespace W9061605Half.'+prefix+'\nopen W9061605Half\n'
    def write(name,dep,body):
        modules.append({'module':name,'dependencies':dep}); (out/(name+'.lean')).write_text(''.join('import '+d+'\n' for d in dep)+opts+namespace+body+'end W9061605Half.'+prefix+'\n')
    body=[];dependencies=[]
    def emit(node):
        nonlocal unit
        idx=unit;unit+=1
        c,n,v=node; name='c'+str(idx); good='good'+str(idx)
        form='def '+name+' : Cell := '+vector(c)+'\n'
        if n<=LIMIT:
            bank={}
            def intern(value):
                if value not in bank:bank[value]=len(bank)
                return bank[value]
            def tree(x):
                _,count,val=x
                if count==1:
                    code=sum(intern(z)<<(16*i) for i,z in enumerate(val))
                    return '(namedLeaf bank'+str(idx)+' '+str(code)+')'
                a,b,m,l,r=val
                return '(.fork '+str(a)+' '+str(b)+' '+str(m)+' '+tree(l)+' '+tree(r)+')'
            term=tree(node)
            b='private def bank'+str(idx)+' : Array ℕ := #['+','.join(map(str,bank))+']\n'
            form+=b+'private def t'+str(idx)+' : Tree := '+term+'\n'
            form+='theorem '+good+' : Good '+name+' := check_sound _ _ (by decide +kernel : check '+name+' t'+str(idx)+' = true)\n'
            mod=prefix+'Part%04d'%idx;write(mod,['ReflectionHalf'],form);dependencies.append(mod)
        else:
            a,b,m,l,r=v;lc,lg=emit(l);rc,rg=emit(r)
            form+='theorem '+good+' : Good '+name+' := by\n  apply fork_sound '+name+' '+str(a)+' '+str(b)+' '+str(m)+' (by decide) (by decide +kernel)\n'
            form+='  · have eqn : changePoint '+name+' '+str(b)+' '+str(m)+' = '+lc+' := funext (by decide +kernel)\n    exact eqn.symm ▸ '+lg+'\n'
            form+='  · have eqn : changePoint '+name+' '+str(a)+' '+str(m)+' = '+rc+' := funext (by decide +kernel)\n    exact eqn.symm ▸ '+rg+'\n'
            body.append(form)
        return name,good
    c,good=emit(top)
    write(prefix,dependencies,''.join(body)+'theorem sparse : Good '+c+' := '+good+'\n')
    return modules

if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('certificate',type=Path);args.add_argument('out',type=Path);args.add_argument('roots',type=int,nargs='*');a=args.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    d=json.loads(lzma.decompress(a.certificate.read_bytes()));roots=a.roots or list(range(64));manifest=[]
    for root in roots:manifest.extend(visit_root(d,root,a.out))
    (a.out/'cell-modules.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n');print(f'{len(roots)} roots, {len(manifest)} proof modules')
