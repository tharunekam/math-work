"""Check every outside-grid and Oleg four-hit transpose against the earlier 475 classes."""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path

from known_affine_grids import registry
from catalog_external_seeds import normalize
from transpose_search import rational_square


def add(reg,seed,source):
    marks,roots,_=seed
    return reg.add(tuple(sorted(roots)),[F(y)**2-roots[0]**2 for y in marks],source,1)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--dir',type=Path,required=True)
    cli.add_argument('--baseline',type=Path,nargs='+',required=True)
    cli.add_argument('--receipt',type=Path,required=True)
    cli.add_argument('--seeds',type=Path,required=True)
    args=cli.parse_args()
    r=registry()
    for path in args.baseline:
        for seed in json.loads(path.read_text()):add(r,seed,{'tag':path.name})
    baseline=len(r.grids); alltrans=[]; new=[]
    for seeds,pattern in [('catalog-outside-seeds.json','outside-grid-{}.json'),('oleg-post-seeds.json','oleg-post-{}.json')]:
        for i,seed in enumerate(json.loads((args.dir/seeds).read_text()),1):
            src=pattern.format(i)
            marks,roots,provenance=seed
            cols=[r*r for r in roots]; known={F(y)**2-cols[0] for y in marks}
            assert len(known)==4
            for n,d,hits in json.loads((args.dir/src).read_text())['additional_rows']:
                t=F(n,d)
                assert hits==[j for j,c in enumerate(cols) if rational_square(c+t)]
                if len(hits)!=4:raise ValueError((src,t,hits))
                ss=normalize(known|{t},[F(cols[j]) for j in hits],
                             dict(source=src,offset=str(t),hits=hits,original=provenance))
                g=add(r,ss,dict(source=src,offset=str(t)))
                if g==baseline+len(new):new.append(ss)
                alltrans.append(dict(source=src,offset=str(t),hits=hits,grid=g))
    args.seeds.write_text(json.dumps(new,indent=2)+'\n')
    args.receipt.write_text(json.dumps(dict(initial=baseline,transposes=alltrans,additional=len(new),witnesses=r.witnesses),indent=2)+'\n')
    print(baseline,alltrans,len(new),len(r.witnesses))


if __name__=='__main__':main()
