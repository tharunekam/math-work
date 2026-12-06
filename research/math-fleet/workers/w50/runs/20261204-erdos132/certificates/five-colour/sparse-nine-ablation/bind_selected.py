"""Bind each selected six-site obstruction to its original, kernel-proved W50 catalogue ID."""
from pathlib import Path
from itertools import permutations,combinations
import hashlib,json,sys
P=Path
def main(catalogue,selected,output):
    data=catalogue.read_bytes()
    assert hashlib.sha256(data).hexdigest()=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e'
    forbidden={w:int(i) for i,f,n,w in (line.split() for line in data.decode().splitlines()) if f=='F' and n=='6'}
    assert len(forbidden)==4835
    pairs=list(combinations(range(6),2));idx={p:i for i,p in enumerate(pairs)}
    bound=[]
    for row in selected.read_text().splitlines():
        assert len(row)==15 and set(row)<=set('0123')
        witness=None
        for perm in permutations(range(6)):
            pal={};v=[]
            for a,b in pairs:
                c=row[idx[tuple(sorted((perm[a],perm[b])))]]
                if c not in pal:pal[c]=str(len(pal))
                v.append(pal[c])
            target=''.join(v)
            if target not in forbidden:continue
            witness=dict(selected=row,catalogue=forbidden[target],source=target,
                         source_site_to_selected=list(perm),selected_colour_to_source=pal);break
        assert witness, row
        bound.append(witness)
    assert len(bound)==len(set(r['catalogue'] for r in bound))
    output.write_text(json.dumps(bound,indent=2)+'\n')
    print('Exactly',len(bound),'distinct selected predicates map to already kernel-proved geometrical six-site exclusions.')
if __name__=='__main__':main(*(P(x) for x in sys.argv[1:]))
