"""Independent arithmetic controls for the frozen square-core proof."""
from pathlib import Path
from itertools import combinations
import subprocess,sys,json,gzip,tempfile,hashlib
import sympy as s

ROOT=Path('research/square_d7').resolve()


def alternate_prime(work):
    text=(ROOT/'three_spectra.cpp').read_text();assert text.count('prime=1009')==1
    (work/'three_spectra.cpp').write_text(text.replace('prime=1009','prime=1013'))
    (work/'two_rotations.cpp').write_bytes((ROOT/'two_rotations.cpp').read_bytes());checks=[]
    for src in ('three_spectra','two_rotations'):
        exe=work/src;subprocess.run(['g++','-std=c++20','-O2','-fsanitize=undefined','-fno-sanitize-recover=all',str(work/(src+'.cpp')),'-o',str(exe)],check=True)
        out=work/(src+'_1013');res=subprocess.run([str(exe),str(out)],check=True,capture_output=True);assert not res.stderr
        orig={tuple(s.split()[:-1]) for s in (ROOT/(src+'_open.txt')).read_text().splitlines()};extra={tuple(s.split()[:-1]) for s in out.read_text().splitlines()};checks.append({'program':src,'prime':1013,'unchanged_surviving_pattern_count':len(orig&extra),'survivors_only_at_1009':len(orig-extra),'survivors_only_at_1013':len(extra-orig),'UBSan_errors':0})
    return checks


def finite_precision(work):
    ans=[]
    for src,out in [('two_ideals.jsonl.gz','two_finite.json'),('two_curves.jsonl.gz','two_curve_finite.json')]:
        txt=work/src[:-3];txt.write_bytes(gzip.decompress((ROOT/src).read_bytes()))
        code='import sys;sys.path.insert(0,sys.argv[1]);import two_finite as f;f.iv.dps=90;f.main(sys.argv[2])'
        r=subprocess.run([sys.executable,'-c',code,str(ROOT),str(txt)],capture_output=True,check=True);assert r.stdout==(ROOT/out).read_bytes();ans.append({'input':src,'dps':90,'identical_output':True})
    return ans


def relaxed_graphs():
    ans=[]
    for row in json.loads((ROOT/'three_ordered.json').read_text())['palettes']:
        raw=[s.sympify(z) for z in row['squared']];rad=set().union(*(v.atoms(s.Pow) for v in raw));rad={v for v in rad if v.exp==s.Rational(1,2)};K=s.QQ.algebraic_field(*rad) if rad else s.QQ
        V={K.from_sympy(v) for v in raw};O=K.one;Z=K.zero;seed={(O,Z),(-O,Z),(Z,O),(Z,-O)};tmp=set()
        for a in V:
            for b in V:
                for c in V:
                    # a,b,c are the distances to (1,0),(-1,0),(0,1).
                    x=(b-a)/(4*O);y=(a+b-2*c)/(4*O);q=x*x+y*y
                    if q+O-2*x==a and q+O+2*x==b and q+O-2*y==c and q+O+2*y in V and (x,y) not in seed:tmp.add((x,y))
        sites=list(tmp);g={i:set() for i in range(len(sites))}
        for i,j in combinations(range(len(sites)),2):
            p,q=sites[i],sites[j]
            if (p[0]-q[0])**2+(p[1]-q[1])**2 in V:g[i].add(j);g[j].add(i)
        def bound(S):
            if not S:return 0
            i=next(iter(S));rest=S-{i}
            return max(bound(rest),1+bound(rest&g[i]))
        mx=bound(set(g));assert mx+4<16
        ans.append({'eligible_extra_sites_ignoring_all_collinearity':len(tmp),'max_total_ignoring_all_collinearity':mx+4})
    return ans


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);print(json.dumps({'alternative_modular_check':alternate_prime(d),'higher_precision':finite_precision(d),'independent_exact_length_graphs':relaxed_graphs()},indent=2))
