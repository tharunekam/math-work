"""Check every concrete reverse-resolution chain and compute its word cube."""
import argparse
import json
from collections import Counter
from pathlib import Path

def mask(row):
    p=n=0
    for l in row:
        if l&1:n|=1<<(l>>1)
        else:p|=1<<(l>>1)
    return p,n

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('packet')
    ap.add_argument('--prefix',default='verified')
    args=ap.parse_args()
    data=json.loads(Path('formula.json').read_text())
    originals=list(map(mask,data['raw']))
    words=data['cases']
    checked=[]
    all_covered=set()
    known={c['index'] for c in words if c['prev']}
    for line in Path(args.packet).read_text().splitlines():
        if not line.strip():continue
        record=json.loads(line)
        i=record['case'];w=words[i]; assert record['word']==w['word']
        used=set();terms=leaves=maxdepth=0
        def visit(tree,path):
            nonlocal terms,leaves,maxdepth
            if isinstance(tree,list):
                v,pos,neg=tree;assert 1<=v<=1925 and all(lit>>1!=v for lit in path)
                visit(pos,path+[2*v]);visit(neg,path+[2*v+1]);return
            leaves+=1;maxdepth=max(maxdepth,len(path))
            extra=list(map(lambda l:mask([l]),w['units']+path))
            refs=tree['parents'];assert refs
            def get(k):
                assert 0<=k<9538+len(extra)
                if 9538<=k<9552:used.add(k-9538)
                return originals[k] if k<9538 else extra[k-9538]
            p,n=get(refs[0])
            for r in refs[1:]:
                q,m=get(r)
                j,k=p&m,q&n
                assert bool(j)!=bool(k) and ((j|k)&((j|k)-1))==0,(i,path,r)
                if j:p=(p^j)|q;n=n|(m^j)
                else:p=(q^k)|p;n=m|(n^k)
            assert not(p|n),(i,path)
            terms+=len(refs)
        visit(record['tree'],[])
        active=sum(1<<b for b in used)
        covered=[s['index'] for s in words if all(s['units'][b]==w['units'][b] for b in used)]
        all_covered.update(covered)
        checked.append(dict(case=i,word=w['word'],unitMask=active,covered=covered,leaves=leaves,refs=terms,depth=maxdepth))
    report={'trees':len(checked),'unions':len(all_covered),'new':len(all_covered-known),'newCases':sorted(all_covered-known),'coveredWithReference143':len(all_covered|known),'certificates':checked}
    Path(args.prefix+'.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print({k:v for k,v in report.items() if k not in ['certificates','newCases']},'depths',Counter(x['depth'] for x in checked),'maxcube',max((len(x['covered']) for x in checked),default=0))
if __name__=='__main__':main()
