"""Independent signed-mask, histogram, interval, and published-bound checks."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse,json,subprocess,tempfile


def naive(l,a,d):
    B=1<<l
    costs=[(l+2)*d]*B
    def visit(i,v,f):
        if i>l:
            if 0<=v<B and f<costs[v]:costs[v]=f
            return
        visit(i+1,v,f)
        visit(i+1,v+(1<<i),f+a)
        visit(i+1,v-(1<<i),f+d-a)
    visit(0,0,0)
    return Counter(costs)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('executable',type=Path);ap.add_argument('tables',type=Path)
    ap.add_argument('receipt',type=Path);ap.add_argument('out',type=Path)
    args=ap.parse_args();folder=Path(__file__).resolve().parent
    samples=0
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);width=td/'widths';width.write_text('1 4 7 10')
        for a,d in [(1,2),(2,5),(3,5),(7,15),(8,15)]:
            tmpfile=td/'counts'
            subprocess.run([str(args.executable),str(a),str(d),'400',str(width),str(tmpfile)],check=True)
            obs={}
            for line in tmpfile.read_text().splitlines():
                l,c,k=line.split()
                obs.setdefault(int(l),Counter())[int(c)]=int(k,16)
            for l,ctr in obs.items():
                assert ctr==naive(l,a,d),(l,a,d);samples+=1
    rows=json.loads(args.receipt.read_text())['rows']
    required={}
    for r in rows:
        for cert in r['price_cover']:
            a,d,k=cert['a'],cert['d'],cert['scaled_cost_at_least'];w=r['width']
            required.setdefault((a,d),{}).setdefault(w,{})[k]=int(cert['event_words'])
    for (a,d),sub in required.items():
        totals={w:{} for w in sub}
        full=args.tables/f'{a}_{d}.tsv'
        with full.open() as f:
            for line in f:
                l,c,n=line.split();w=int(l)
                if w in sub:totals[w][int(c)]=int(n,16)
        for w,tests in sub.items():
            counts=totals[w]
            assert sum(counts.values())==1<<w
            for k,n in tests.items():assert n==sum(v for u,v in counts.items() if u>=k)
    matched=0;prices=0
    for r in rows:
        w,m=r['width'],r['budget']
        covered=F(m,w);stop=1-F(m-1,w-1);bound=0
        for cert in r['price_cover']:
            a,d,k=cert['a'],cert['d'],cert['scaled_cost_at_least']
            L,R=map(F,cert['covers'])
            assert L<=covered and R>=L
            # For a price to the left of the putative maximizer, compare
            # its rightmost case using interpolation from theta=0. For
            # the other direction, compare the left endpoint using theta=1.
            phi=F(a,d)
            if R>=phi:assert F(a*m,R)>k-1
            if L<=phi:assert d+F((m-1)*(d-a),1-L)>k-1
            covered=max(R,covered);bound+=int(cert['event_words']);prices+=1
        assert covered>=stop and int(r['bad_upper'])==min(bound,1<<w)
        ref=folder/f'packed-bad-budget-{m}.json'
        if ref.exists() and w<=120:
            assert int(r['bad_upper'])>=int(json.loads(ref.read_text())['rows'][w-1]['bad'])
            matched+=1
    report={'scope':'audit of the finite scalar upper-bound arithmetic','rows':len(rows),
            'detector_certificates_verified':prices,'rows_compared_to_exact_integer_bad_counts':matched,
            'direct_ternary_mask_histograms_compared':samples}
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(report)
if __name__=='__main__':main()
