"""Classify outsider words using exact parallel-chord and symmetry certificates."""
import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path
import re
from sparse_star_witness import Z,I,T,add,sub,mul,scale

def chord_data(c):
    hept=c=='hept'
    order=[0,1,2,3,4,5,6] if hept else [0,1,3,2,4,5,6]
    old=[I,T,(1,-2,1)] if hept else [I,(4,0,0),(3,0,0)]
    word=0x101021148a04a440 if hept else 0x2201490002440000
    def edge(i,j):
        a,b=sorted([order[i],order[j]])
        return Z if a==b else old[(word>>(3*(a*(13-a)//2+b-a-1)))%8]
    chords=list(itertools.combinations(range(0 if hept else 1,7),2))
    def parallel(i,j,k,l):
        h=sub(add(edge(i,l),edge(j,k)),add(edge(i,k),edge(j,l)))
        return mul(h,h)==scale(4,mul(edge(i,j),edge(k,l)))
    table=[[parallel(i,j,k,l) for k,l in chords] for i,j in chords]
    return edge,chords,table

def group(src,c):
    head=src.split('def bank')[0]
    part=(head.split('| .hex=>')[1].split('| .hept=>')[0] if c=='hex' else head.split('| .hept=>')[1])
    return [list(map(int,x.split(','))) for x in re.findall(r'!\[([0-9,]+)\]',part)]
def classify(src,rows,c):
    hept=c=='hept';radix,offset=(5,0) if hept else (4,1)
    edge,chords,parallel=chord_data(c)
    perms=group(src,c)
    assert all(edge(i,j)==edge(g[i],g[j]) for g in perms for i in range(7) for j in range(7))
    def boundary_matches(col):
        for a,(i,j) in enumerate(chords):
            if col[i]!=col[j]:continue
            for b,(k,l) in enumerate(chords):
                if (col[k]==col[l])!=parallel[a][b]:return 1+21*a+b
            return None
        raise AssertionError('missing pigeonhole pair')
    def digits(w):
        return [(w//(radix**i))%radix+offset for i in range(7)]
    selected=[r for r in rows if r[0]==c and boundary_matches(digits(r[1])) is None]
    byWord={}
    for index,r in enumerate(selected):
        orig=digits(r[1])
        for gi,g in enumerate(perms):
            col=[orig[g[i]] for i in range(7)]
            code=sum((v-offset)*radix**i for i,v in enumerate(col))
            if code in byWord:
                assert byWord[code][0]==index
            else:byWord[code]=(index,gi)
    hints=[];n=collections.Counter(); filtered=collections.Counter()
    for w in range(radix**7):
        col=digits(w);eligible=4 in col and (not hept or len(set(col))>=4)
        if not eligible:h=0;n['ineligible']+=1
        else:
            h=boundary_matches(col)
            if h is None:
                index,gi=byWord[w]
                h=442+16*index+gi;n['realizable_equality_pattern']+=1
                filtered[selected[index][2]]+=1
            else:n['parallel_chord_obstruction']+=1
        hints.append(h)
    assert len(selected)==(96 if hept else 87)
    # Independent hint decoder; no search or classification needed.
    for w,h in enumerate(hints):
        col=digits(w)
        if h==0:
            assert 4 not in col or (hept and len(set(col))<4)
        elif h<442:
            a,b=divmod(h-1,21);i,j=chords[a];k,l=chords[b]
            assert col[i]==col[j] and (col[k]==col[l])!=parallel[a][b]
        else:
            i,j=divmod(h-442,16);orig=digits(selected[i][1])
            assert col==[orig[a] for a in perms[j]]
    return {'kind':c,'representatives':len(selected),'raw':dict(n),'targets':dict(filtered),
            'parallel_masks':[sum(v<<i for i,v in enumerate(line)) for line in parallel]},selected,hints

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('bank',type=Path)
    ap.add_argument('certificates',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args();out=args.output;out.mkdir(exist_ok=True)
    rows=[json.loads(l) for l in args.certificates.read_text().splitlines()]
    shapes=[];selected=[]
    for c in ['hex','hept']:
        summary,sub,hints=classify(args.bank.read_text(),rows,c)
        shapes.append(summary);selected.extend(sub)
        (out/(c+'-hints.json')).write_text(json.dumps(hints,separators=(',',':'))+'\n')
    (out/'axis-certificates.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in selected))
    (out/'summary.json').write_text(json.dumps(shapes,indent=2)+'\n')
    print(json.dumps(shapes))
if __name__=='__main__':main()
