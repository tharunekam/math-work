"""Exact cube-isomorphism classification for two finite lists of 682-edge Q8 graphs."""
from collections import Counter,defaultdict
from pathlib import Path
from q8_boundary_search import slot,square_masks,verify
import sys


def graphs(path):
    return [int(l,16) for l in Path(path).read_text().splitlines()]


def isomorphic(a,b,ca,cb):
    count=Counter(ca)
    x=min(range(256),key=lambda v: (count[ca[v]],ca[v]))
    for y in range(256):
        if ca[x]!=cb[y]:
            continue
        options=[[j for j in range(8) if a[x][i]==b[y][j] and ca[x^(1<<i)]==cb[y^(1<<j)]]
                 for i in range(8)]
        def visit(order,used):
            if len(order)==8:
                image=[y]*256
                for v in range(1,256):
                    k=(v&-v).bit_length()-1
                    image[v]=image[v^(1<<k)] ^ (1<<order[k])
                return all(a[v^x][i]==b[image[v]][order[i]] for v in range(256) for i in range(8))
            return any(visit(order+[j],used|{j}) for j in options[len(order)] if j not in used)
        if visit([],set()):
            return True
    return False


def main():
    lists=[graphs(path) for path in sys.argv[1:]]
    gs=sorted(set().union(*map(set,lists)))
    faces=square_masks()
    for g in gs:
        verify(g,682,faces)
    flags=[[[g>>slot(x,i)&1 for i in range(8)] for x in range(256)] for g in gs]
    colors=[[sum(row) for row in a] for a in flags]
    for _ in range(4):
        palette={}
        colors=[[palette.setdefault((cv[x],tuple(sorted((a[x][j],cv[x^(1<<j)]) for j in range(8)))),len(palette))
                 for x in range(256)] for cv,a in zip(colors,flags)]
    keys=defaultdict(list)
    labels={}
    for m,g in enumerate(gs):
        key=tuple(sorted(colors[m]))
        for i in keys[key]:
            if isomorphic(flags[m],flags[i],colors[m],colors[i]):
                labels[g]=i
                break
        else:
            keys[key].append(m)
            labels[g]=m
    sets=[{labels[g] for g in seq} for seq in lists]
    print("labelled union",len(gs),"four-round signatures",len(keys),"cube isometry classes",len(set(labels.values())))
    print("classes in each input",[len(L) for L in sets])
    if len(sets)==2:
        print("common classes",len(sets[0]&sets[1]),"additional in second",len(sets[1]-sets[0]))
    print("class counts by empty and two-edge faces",sorted(Counter((sum(not h&f for f in faces),
          sum((h&f).bit_count()==2 for f in faces)) for h in (gs[i] for i in set(labels.values()))).items()))


if __name__=="__main__":
    main()
