"""Finite arithmetic used by the Sidon construction of impossible triangular preimages."""
from pathlib import Path
from itertools import combinations
import json

p=Path(__file__).resolve().parent
data=json.loads((p/'seeds.json').read_text())


def edge_word(word):
    return ''.join(str(abs(int(a)-int(b))) for a,b in zip(word,word[1:]))


def transfer(states, word):
    for d in map(int,word):
        states={v for v in range(10) if any(abs(u-v)==d for u in states)}
    return states


def triangular(j):
    return j*(j+1)//2


def mask(states):
    return sum(2**s for s in states)


all_words={edge_word(str(x).zfill(4)) for x in range(10000)}
tri_words={edge_word(str(triangular(n)%10000).zfill(4)) for n in range(20000)}
targets={str(triangular(j)%1000).zfill(3) for j in range(2000)}
missing=sorted(int(w) for w in (all_words&targets)-tri_words)
assert missing==data['suffixes']
preimages={w:[str(x).zfill(4) for x in range(10000) if int(edge_word(str(x).zfill(4)))==w] for w in missing}
assert all(len(v)==2 and all(int(s)%5==2 for s in v) for v in preimages.values())
classes={j for j in range(2000) if triangular(j)%1000 in missing}
assert len(classes)==24 and {row['class'] for row in data['seeds']}==classes
for rem in missing:
    assert sorted(j for j in classes if triangular(j)%1000==rem)==data['index_residues'][str(rem)]
for row in data['seeds']:
    b,scale=row['b'],row['scale']; c=(2*b+1) if scale==2 else 10*b+5
    assert scale in (1,2) and b%2000==row['class']
    assert row['triangle']==triangular(b) and str(c)==row['coefficient']
    state=transfer(set(range(10)),str(triangular(b))[::-1]);history=[]
    while state and mask(state) not in history:
        history.append(mask(state));state=transfer(state,str(c)[::-1])
    assert state and history==row['states'] and history.index(mask(state))==row['cycle_start']
    # Physical positive controls at all 31 nonempty subsets of a five-point Sidon set.
    prime=5
    exponents=[16*(2*prime**2+2*prime*i+i*i%prime) for i in range(prime)]
    for size in range(1,6):
        for subset in combinations(exponents,size):
            j=b+scale*sum(10**i for i in subset)
            w=str(triangular(j)); assert int(w[-3:]) in missing and j%2000==row['class']
            # Zero steps fix every state. This shortens these otherwise long exact checks.
            assert transfer(set(range(10)),w.replace('0',''))
print(json.dumps({'exact_suffixes':missing,'index_classes_mod_2000':len(classes),'four_digit_preimages':preimages,'seed_cycles':len(data['seeds']),'physical_controls':24*31},sort_keys=True))
