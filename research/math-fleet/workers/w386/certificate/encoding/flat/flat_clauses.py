"""Compare exact shallow dictionary encodings for every learned clause, in geometry row order."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
from math import log2
import gzip, json, sys
from reason_codec import trace
from memo_cut import rice
from render import table,HERE,packed

def size(vals):return len(table('cl',vals).encode())
def main(mode):
    rows,n,ng,h=trace(mode)
    sets=[set(r) for r in rows[n:]]
    counts=Counter(l for row in sets for l in row)
    ranking=dict(zip(sorted(counts,key=lambda x:(-counts[x],x)),range(len(counts))))
    bits=lambda x:max(x.bit_length(),1)
    best={}
    def stats(name,ls):
        best[name]={'actual':size(ls),'payload_bits':sum(bits(t) for t in ls)}
    stats('fixed12',[packed(sorted(s),12) for s in sets])
    for k in range(3,9):
        stats('rice_original_'+str(k),[rice(sorted(s),k) for s in sets])
        stats('rice_rank_'+str(k),[rice(sorted(ranking[l] for l in s),k) for s in sets])
    # Shared binary trie of literal prefixes; leaf suffixes are native small offsets.
    # Dictionary candidates are earlier clauses near the current one under an inverted-index search.
    inv=defaultdict(list);previous=[];hist=Counter();strategies={}
    trie={};nodes=0;depths=Counter();tot=0
    for s in sets:
        tree=trie
        for d,l in enumerate(sorted(s,key=ranking.get),1):
            if l not in tree:tree[l]={};nodes+=1;depths[d]+=1
            tree=tree[l]
        tot+=len(s)
    for k in (3,4,5,6,7):
        options=[]
        # Fixed prototypes can be placed in a single literal table. No replay depth or recursive lookup.
        maxdir=1024
        dictionary=[]
        for j,s in enumerate(sets):
            if not s:options.append((None,0));continue
            q=Counter()
            for l in s:
                for d in inv[l]:q[d]+=1
            candidates=q.most_common(48)
            def word(s):return rice(sorted(ranking[l] for l in s),k)
            direct=word(s)
            w=direct.bit_length()
            entry=(w,None,direct)
            for d,_ in candidates:
                v=word(s^dictionary[d])
                charge=v.bit_length()+10
                if charge<entry[0]:entry=(charge,d,v)
            if len(dictionary)<maxdir and entry[0]+5>=w and len(s)>2:
                d=len(dictionary);dictionary.append(s)
                for l in s:inv[l].append(d)
            options.append(entry[1:])
        refs=[0 if d is None else d+1 for d,_ in options]
        entries=[v for _,v in options]
        price=size(refs)+size(entries)+size([word(a) for a in dictionary])
        strategies[k]=dict(prototypes=len(dictionary),bytes=price,delta_literals= sum(len(sets[i]^dictionary[d]) if d is not None else len(sets[i]) for i,(d,v) in enumerate(options)))
        inv.clear()
    d={'mode':mode,'learned':len(sets),'total_literals':tot,'distinct_literals':len(counts),'trie_nodes':nodes,'depths':depths,'baseline':best,'prototype':strategies}
    (HERE/(mode+'-flat.json')).write_text(json.dumps(d,indent=2)+'\n')
    print(mode,'literals',tot,'trie',nodes,'least rice',min((v['actual'],s) for s,v in best.items()),'prototype',strategies)
if __name__=='__main__':main(sys.argv[1])
