"""Derive the physical data for a second global-incidence replay, checking each rooted pencil against archived pieces."""
from itertools import combinations
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
sp=spec_from_file_location('audit',H/'verify-pencil-sums.py');a=module_from_spec(sp);sp.loader.exec_module(a)
g=a.g;add,sub,neg,check=g.add,g.sub,g.neg,g.check
def load(name):return g.load(H/name)

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--input',type=Path,required=True);parser.add_argument('--audit-input',type=Path,required=True);args=parser.parse_args()
    corpus=load('direct-census.json');rels=load('bare-unconditional-merged-planes.json')
    rows=g.checked_rows(corpus,rels,load('nonvector-fragments.json'));Fs=[r[1] for r in rows];D=g.relations.geometry(corpus['sample_record'])
    V=2187;ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443}
    source=args.input.open();words=iter(map(int,source.read().split()));read=lambda n:[next(words) for _ in range(n)];seq=lambda:read(next(words))
    check(read(3)==[3481,37,218],'wrong dimensions')
    packed=read(436);check(dict(zip(packed[::2],packed[1::2]))==D,'wrong geometry')
    components,alignment=a.all_pencils(Fs,D);lines=[]
    for i in range(37):
        L=read(3);groups=sorted(seq() for _ in range(next(words)))
        check(components[i]==groups,'independently reconstructed physical components differ')
        check(len(set(L))==3 and D[sub(L[0],L[1])]==add(L[0],add(L[1],L[2])),'not a physical line')
        lines.append(L)
    check(lines==sorted(lines),'lines out of order')
    P=g.direct([0,1,3],D);check(len(P)==27,'not a whole plane')
    planes={frozenset(add(x,o) for x in P) for o in range(V)};through={x:[] for x in range(V)}
    for Q in planes:
        for x in Q:through[x].append(Q)
    # The auditor's input contains only first principles and independent geometry, not
    # the discovery program's choice of root for any component, or any computed cell status.
    with args.audit_input.open('w') as out:
        def put(*n):out.write(' '.join(map(str,n))+'\n')
        put(len(Fs),len(lines),len(D));put(*(v for u,t in sorted(D.items()) for v in (u,t)))
        for line,C in zip(lines,components):
            put(*line,len(C))
            for part in C:put(len(part),*part)
        for f,F in enumerate(Fs):
            check(seq()==F,'fragment mismatch');expected=a.base_exclusion(F,ns,D,through)
            check(set(seq())==expected,'initial forbidden cells disagree');al=read(3*next(words))
            physical=set(alignment[f]);check({tuple(al[i:i+2]) for i in range(0,len(al),3)}==physical,'wrong alignment list')
            for i in range(0,len(al),3):
                line,o,anchor=al[i:i+3];check(add(o,anchor) in F and anchor not in lines[line],'invalid off-line owner')
            put(len(F),*F);put(len(expected),*sorted(expected))
            # Anchor chosen exclusively from actual points of F.
            put(len(physical),*(k for line,o in sorted(physical) for k in (line,o)))
    check(next(words,None) is None,'trailing input')
    print('Verified all 37 line classes, 3,481 physical fragments, their translates and every initial forbidden point.')

if __name__=='__main__':main()
