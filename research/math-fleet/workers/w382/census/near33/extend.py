"""Compare every 33-site seed extension with the independent census of all 21-point halves."""
from itertools import combinations
from pathlib import Path
import hashlib,json,collections,sys
here=Path(__file__).resolve().parent
import argparse
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('ranks',type=Path,help='raw 2^20-byte table from the audited Table20 artifact')
cli.add_argument('--corpus',type=Path,default=here.parent/'population21')
args=cli.parse_args()
census=args.corpus
out=set();counts=collections.Counter();by_seed={}
for k in (18,19):
    for word in map(int,(here/f'{k}.tsv').read_text().splitlines()):
        candidates=[]
        for c in combinations(range(12),21-k):
            mask=(word<<12)+sum(1<<j for j in c)
            if any(mask & (mask>>d) & (mask>>(2*d)) & (mask>>(3*d)) for d in range(1,15)):continue
            out.add(mask);candidates.append(mask)
        counts[k]+=len(candidates);by_seed[word]=candidates
other=set();entire=0
for part in json.loads((census/'manifest.json').read_bytes())['chunks']:
    raw=(census/part['name']).read_bytes();assert hashlib.sha256(raw).hexdigest()==part['sha256']
    v=part['prior'];delta=shift=0
    for b in raw:
        delta|=(b&127)<<shift
        if b&128:shift+=7;continue
        v+=delta;delta=shift=0;entire+=1
        if (v&4095).bit_count()<=3:other.add(v)
    assert v==part['last'] and delta==0 and shift==0
assert out==other and entire==8281508
ranks=args.ranks.read_bytes()
assert hashlib.sha256(ranks).hexdigest()=='e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
assert len(ranks)==1<<20
sys.path.insert(0,str(here.parent));from decision_programs import forced
def rank45(w):
    permits=((1<<45)-1)&~(forced(w)>>45)
    dp=[0]+[46]*45;prev=[0]*46
    for i in range(45):
        for n in range(1,min(20,45-i)+1):
            c=dp[i]+ranks[(permits>>i)&((1<<n)-1)]
            if c<dp[i+n]:dp[i+n]=c;prev[i+n]=n
    parts=[];j=45
    while j:n=prev[j];parts.append(n);j-=n
    return dp[45],list(reversed(parts))
rank_words={};rank_seeds={};covered=set()
for w in out:rank_words[w]=rank45(w)
for v,words in by_seed.items():
    if words:
        rank_seeds[v]=rank45(v<<12)
        if rank_seeds[v][0]<=19:covered.update(words)
root=set(w for w,x in rank_words.items() if x[0]<=19)
summary={'independent_corpus':entire,'exact_18_seeds':1070,'exact_19_seeds':6,'physical_halves_by_seed_population':dict(counts),'extendible_seeds':len(rank_seeds),'physical_halves':len(out),'window_only_partition':len(covered),'complete_half_partition':len(root),'after_right_branching':len(out-root),'word_root_histogram':dict(sorted(collections.Counter(v[0] for v in rank_words.values()).items())),'seed_root_histogram':dict(sorted(collections.Counter(v[0] for v in rank_seeds.values()).items()))}
(here/'rank-programs.json').write_text(json.dumps({'summary':summary,'words':rank_words,'seeds':rank_seeds},separators=(',',':'))+'\n')
(here/'extendible.json').write_text(json.dumps({v:lst for v,lst in by_seed.items() if lst},separators=(',',':'))+'\n')
print(json.dumps(summary),flush=True)
