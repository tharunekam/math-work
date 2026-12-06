"""Look for the shortest primitive algebraic or two-circle exclusion in every sparse clique join terminal."""
import itertools
from collections import Counter
import json
from pathlib import Path
import sys
from functools import lru_cache
def pairs(n):
    return list(itertools.combinations(range(n),2))
def circle(word):
    M=dict(zip(pairs(10),word))
    for a,b in pairs(10):
        columns={}
        for x in range(10):
            if x in (a,b):
                continue
            key=(M[tuple(sorted((a,x)))],M[tuple(sorted((b,x)))])
            columns.setdefault(key,[]).append(x)
            if len(columns[key])==3:
                return [a,b]+columns[key]
def word_maps(source):
    n=source["n"]
    matrix=dict(zip(pairs(n),source["pattern"]))
    for p in itertools.permutations(range(n)):
        yield tuple(matrix[tuple(sorted((p[x],p[y])))] for x,y in pairs(n)), p
def normalize(word):
    names={}
    return tuple(names.setdefault(c,len(names)) for c in word)
def main(sources,received,out):
    small=[json.loads(l) for l in sources.read_text().splitlines()]
    index={}
    for id,shape in enumerate(small):
        for word,p in word_maps(shape):
            index.setdefault(normalize(word), (id,p))
    nine=pairs(10);col={e:i for i,e in enumerate(nine)};family=[]
    for n in (4,5):
        for sites in itertools.combinations(range(10),n):
            family.append((sites,[col[a,b] for a,b in itertools.combinations(sites,2)]))
    all_rows=[];fail=[]
    for g in range(8):
        freqs=Counter()
        for row in (received/f"ten-bad{g}.txt").read_text().splitlines():
            word=tuple(map(int,row))
            w=circle(word)
            if w:
                result={"case":"two-circles","sites":w}
            else:
                choices=[]
                for sites,columns in family:
                    key=normalize(tuple(word[i] for i in columns))
                    if key in index:
                        idx,p=index[key]
                        template=small[idx]
                        inverse=[sites[p.index(i)] for i in range(len(sites))]
                        colours={}
                        for (i,j),c in zip(pairs(len(sites)),template["pattern"]):
                            value=word[col[tuple(sorted((inverse[i],inverse[j])))]]
                            if colours.setdefault(c,value)!=value: raise AssertionError("edge map")
                        if len(set(colours.values()))!=len(colours):raise AssertionError("colour map")
                        choices.append((max(template["pattern"]),len(sites),idx,inverse,colours))
                if choices:
                    _,_,idx,vertices,colours=min(choices)
                    result={"case":"level5","primary_index":idx,"sites":vertices,"colours":colours}
                else:
                    result={"case":"pending"};fail.append(row)
            freqs[str(result["case"])+"-"+str(result.get("primary_index",""))]+=1
            all_rows.append({"graph":g,"word":row,"exclusion":result})
        print(g,dict(freqs),flush=True)
    out.write_text("".join(json.dumps(x,sort_keys=True,separators=(",",":"))+"\n" for x in all_rows))
    print("total",len(all_rows),"unexplained",len(fail),flush=True)
    if fail:print(fail[:2])
if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))
