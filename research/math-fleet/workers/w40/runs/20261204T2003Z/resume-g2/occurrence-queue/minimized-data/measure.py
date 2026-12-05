"""Evaluate exact sorted geometric-core encodings with only Lean natural numeral literals."""
from pathlib import Path
from math import lgamma,log,comb
from collections import Counter
from hashlib import sha256
import json,time,sys
here=Path(__file__).resolve().parent;program=here.parent.parent/'reflection-program'
sys.path.insert(0,str(program));from bundle import groups,delta_page,packtree,indices
def logchoose(n,k):
    if k==0 or k==n:return 0.
    return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
def rank(positions,n):
    # Exchangeably distributed fixed-cardinality subset, represented in lexicographic order.
    k=len(positions);total=comb(n,k);value=0;j=0
    for i in range(n):
        if k==0 or k==n-i:break
        yes=total*k//(n-i)
        if i==positions[j]:j+=1;k-=1;total=yes
        else:value+=yes;total-=yes
    return value
def gamma(n):return 2*n.bit_length()-1
def lengthbits(n):return max(1,n.bit_length())
def rice(seq,b):return sum((x>>b)+1+b for x in seq)
def main():
    mini,trees,units,directfile,oldman,out=map(Path,sys.argv[1:]);mins=[tuple(map(int,x.split())) for x in mini.read_text().splitlines()]
    trs=[x.split() for x in trees.read_text().splitlines()];units=[x.split() for x in units.read_text().splitlines()]
    skip=[x.split()[2]=='closed' for x in directfile.read_text().splitlines()]
    known={x['i'] for x in json.loads(oldman.read_text())}
    seen=[];start=time.monotonic()
    for count in [988,852]:
        selected=[i for i in range(1899) if not skip[i] and (count==988 or i not in known)];assert len(selected)==count
        rows=[(i,sum(1<<x for x in mins[i]),max(1,len(trs[i])-4),None) for i in selected]
        for k in [4,8,12,16,24,32,48,64]:
            bases,assign=groups(rows,k);gsets=[sorted(indices(u)) for u,_,_ in bases]
            gi={selected[i]:g for i,g in assign.items()}
            rec=[((packtree(list(map(int,tr[4:])))<<6|gi.get(i,0))<<18)|(int(units[i][1][1:])<<9)|int(units[i][0][1:]) for i,tr in enumerate(trs)]
            recordBytes=sum(len(hex(n))+1 for n in rec)+80*53+3
            for strata in [1,3,5,8]:
                strataBy=[];basebytes=0;rowmeta=0;matrix=0.;ricebits=0;freq=Counter()
                groupCounts=[];forGroup=[[] for _ in range(k)]
                for i in selected:forGroup[gi[i]].append(i)
                for g,js in enumerate(forGroup):
                    freq=Counter(x for j in js for x in mins[j])
                    # Quantile bins in log frequency: common and rare rows per group are both sorted by ordinal.
                    bnds=max(1,max(freq.values()).bit_length());parts=[[] for _ in range(strata)]
                    for x in gsets[g]:
                        pos=min(strata-1,(freq[x].bit_length()-1)*strata//bnds);parts[pos].append(x)
                    parts=[p for p in parts if p];groupCounts.append(len(parts))
                    for p in parts:
                        pages=[delta_page(p[j:j+32]) for j in range(0,len(p),32)]
                        basebytes+=sum(len(hex(n))+1 for n in pages)+36
                    for j in js:
                        target=set(mins[j]);bits=0.;rb=0
                        for p in parts:
                            positions=[ii for ii,x in enumerate(p) if x in target];hits=len(positions);n=len(p)
                            bits+=logchoose(n,hits)
                            rowmeta+=gamma(hits+1)
                            gaps=[b-a-1 for a,b in zip([-1]+positions,positions)]
                            rb+=min([rice(gaps,b) for b in range(1,12)]+[n])+4
                        matrix+=bits;ricebits+=rb
                shared=basebytes+recordBytes;meta=rowmeta/4;fixed=3*count+1200
                seen.append(dict(residuals=count,groups=k,strata=strata,exact_rows=sum(len(mins[i]) for i in selected),distinct_group_rows=sum(len(x) for x in gsets),base_bytes=basebytes,tree_bytes=recordBytes,rank_information_bytes=round(matrix/4),cardinality_metadata_bytes=round(meta),estimated_enumerative_lean_numerals=round(shared+meta+matrix/4+fixed),estimated_rice_lean_numerals=round(shared+meta+ricebits/4+fixed)))
            print(count,k,'best',min(r['estimated_enumerative_lean_numerals'] for r in seen if r['residuals']==count and r['groups']==k),flush=True)
    out.write_text(json.dumps(dict(input_sha256=sha256(mini.read_bytes()).hexdigest(),elapsed=time.monotonic()-start,measurements=seen),indent=2)+'\n')
if __name__=='__main__':main()
