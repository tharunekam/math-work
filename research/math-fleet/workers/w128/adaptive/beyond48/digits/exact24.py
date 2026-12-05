"""Generate packed pure-kernel replays certifying the exact two 24-element extremizers."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from classify import NAMESPACE, get_case, prepare, wrap

TARGET = 'FourTermInterval.DensitySweep.ExactExtrema24'
POSITIONS = [7, 18, 30, 39, 11]


def cube(dest, number, selective=False):
    with TemporaryDirectory(dir=dest) as temporary:
        tmp = Path(temporary)
        pieces, original, stats = prepare(tmp, number, selective)
        tag = f'ExactCube{number:02d}'
        modules = []
        for old in [*pieces, original]:
            body = (tmp / (old + '.lean')).read_text()
            name = old.replace(original, tag)
            if original in old:
                body = 'import ExactExtrema24\n' + body.replace(original, tag)
                for source, target in [('Classification46.Branch','Branch'),('Classification46.split','split'),
                                       ('Classification46.exception','exceptional'),('classLeaf (d :=','standard (d :=')]:
                    body=body.replace(source, TARGET+'.'+target)
            out = dest / (name + '.lean')
            if not out.exists() or out.read_text() != body:
                out.write_text(body)
            modules.append(name)
        return modules, stats


def prefix(n):
    bits = [(0,0)] if n < 32 else [(0,1),(1,int(n >= 64))]
    bits += [(i, (n >> j) & 1) for j,i in enumerate(POSITIONS)]
    return ([i for i,v in reversed(bits) if v], [i for i,v in reversed(bits) if not v])


def joins():
    def subtree(base, j, key):
        if j == len(POSITIONS):
            return f'{NAMESPACE}.ExactCube{base+key:02d}.finished'
        yes = subtree(base, j+1, key | (1<<j))
        no = subtree(base, j+1, key)
        return f'(split {POSITIONS[j]} {yes} {no})'
    return f'(split 0 (split 1 {subtree(64,0,0)} {subtree(32,0,0)}) {subtree(0,0,0)})'


def finish():
    return wrap([f'ExactCube{i:02d}' for i in range(96)], TARGET, [
        'theorem classified : Branch [] [] := ' + joins(),
        'theorem all24 {s : Nat → Bool} (free : Free s 45) : Outcome s := classified s free (by simp) (by simp)',
        'theorem bound45 {s : Nat → Bool} (free : Free s 45) : count s 0 45 ≤ 24 := width45 classified free',
        'theorem boundSuffix {s : Nat → Bool} (free : Free s 90) (size : count s 0 45=24) : count s 45 45 ≤ 16 := density24 classified free size',
        '#print axioms all24', '#print axioms bound45', '#print axioms boundSuffix'])


def structure():
    params, term = [], joins()
    for n in range(96):
        yes,no = prefix(n)
        params.append(f'(c{n} : Branch {yes} {no})')
        term = term.replace(f'{NAMESPACE}.ExactCube{n:02d}.finished', f'c{n}')
    examples = []
    def inspect(node, yes, no):
        if node[0] == 's':
            _,i,a,b = node
            inspect(a, [i,*yes], no)
            inspect(b, yes, [i,*no])
        elif node[0]=='e':
            j=node[1]
            examples.append(f'theorem exception{j}Actual : Branch {yes} {no} := exceptional{j} (by decide +kernel)')
    for n in (73,75):
        inspect(get_case(n)['tree'],*prefix(n))
    assert len(examples)==2
    return wrap(['ExactExtrema24'], TARGET+'.Preflight', [
        *examples,'theorem assembly\n  '+'\n  '.join(params)+' : Branch [] [] := '+term,
        '#print axioms assembly','#print axioms exception0Actual','#print axioms exception1Actual'])


def main():
    p = argparse.ArgumentParser()
    p.add_argument('destination', type=Path)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=96)
    p.add_argument('--selective-atoms',action='store_true')
    p.add_argument('--structure-only',action='store_true')
    args = p.parse_args()
    dest=args.destination.resolve()
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'Exact24Preflight.lean').write_text(structure())
    if args.structure_only: return
    if not 0 <= args.start <= args.stop <= 96: raise ValueError('Expected 0 ≤ start ≤ stop ≤ 96')
    stats=[]
    for n in range(args.start,args.stop):
        _,info=cube(dest,n,args.selective_atoms)
        stats.append(info)
    (dest/'VerifiedExact24.lean').write_text(finish())
    if args.start == 0 and args.stop == 96:
        manifest={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(dest.glob('*.lean'))}
        (dest/'exact24-manifest.json').write_text(json.dumps({'modules':manifest,'cubes':stats},indent=2)+'\n')


if __name__=='__main__': main()
