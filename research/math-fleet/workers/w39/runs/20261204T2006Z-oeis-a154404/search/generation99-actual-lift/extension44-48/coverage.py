# Independent coverage/summary of the selected exact census, not a primality test.
import hashlib, json, sys
from collections import Counter
from pathlib import Path
from itertools import zip_longest
lo,hi,M=1808757749704855,1999999999999999,7420738134810
f=[0,1]
while f[-1]<=hi:f.append(f[-1]+f[-2])
import math
c=[1]
for t in range(1,100):
    c.append(math.comb(2*t,t)//(t+1))
    if c[-1]>hi:break
h=Counter(x+y for x in f[2:] for y in c[1:] if x+y+3<=lo)
assert len(h)==2107 and sum(h.values())==2116
assert not any(lo-2<x+y<=hi-3 for x in f[2:] for y in c[1:])
def lifts():
    prev=-1
    for line in open('tail.tsv'):
        r,k=map(int,line.split())
        assert prev<r<M and r%2 and 121<=k<=123
        prev=r
        for n in range(lo+(r-lo)%M,hi+1,M):yield n,k
hist=Counter(); rankhist=Counter(); classes=Counter(); selected=Counter(); ranktotal=0; total=0; indexed=0; distinct=0; minimum=10**9; winners=[]; minlate=10**9; minlate_n=[]
with open('rank.tsv') as ranks,open('census.tsv') as counts:
    for expected,line in zip_longest(lifts(),ranks):
        assert expected is not None and line is not None
        n,k,score=map(int,line.split());assert (n,k)==expected
        ranktotal+=1;rankhist[score]+=1;classes[k]+=1
        if score<minlate:minlate=score;minlate_n=[]
        if score==minlate:minlate_n.append(n)
        if not 44<=score<=48:continue
        row=next(counts).rstrip('\n').split('\t')
        assert len(row)==5
        nn,ss,d,a=map(int,row[:4]);assert (nn,ss)==(n,score)
        ws=list(map(int,row[4].split(','))) if row[4] else []
        assert len(ws)==d and ws==sorted(set(ws)) and all(z in h and z%2==0 for z in ws)
        assert sum(h[z] for z in ws)==a
        total+=1;selected[k]+=1;hist[a]+=1;indexed+=a;distinct+=d
        if a<minimum:minimum=a;winners=[]
        if a==minimum:winners.append({'n':n,'late':score,'early':k,'shifts':ws})
    assert not counts.readline()
assert total==sum(v for k,v in rankhist.items() if 44<=k<=48)
def sha(path):
    s=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b)
    return s.hexdigest()
files=['classes.tsv','prefix.tsv','tail.tsv','rank.tsv','census.tsv','enum.log','census.log']
out={'ranked_targets':ranktotal,'selected_exact_targets':total,'ranked_by_early':dict(sorted(classes.items())),'selected_by_early':dict(sorted(selected.items())),'rank_histogram':dict(sorted(rankhist.items())),'count_histogram':dict(sorted(hist.items())),'indexed':indexed,'distinct':distinct,'minimum':minimum,'minimizers':winners,'minimum_late':minlate,'minimum_late_targets':minlate_n,'zeros':hist[0],'sha256':{p:sha(p) for p in files},'class_histogram':dict(sorted(Counter(int(l.split()[1]) for l in open('tail.tsv')).items()))}
assert out['sha256']['prefix.tsv']=='80cd9e4756c296dbbc56e3ccb97ebdce112d8da955ea8179f61f352d7c827c90'
assert out['sha256']['rank.tsv']=='eeb93e4be9abd51ff8dc44e6d287b6427d156ad47932afd75ace4762e00b00b4'
print(json.dumps(out,sort_keys=True,separators=(',',':')))
