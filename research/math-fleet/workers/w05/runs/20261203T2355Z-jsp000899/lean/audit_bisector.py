"""Match Lean's embedded data against the geometric catalog and each pair index."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import ast
import hashlib
import json
import re

HERE=Path(__file__).resolve().parent
PAIRS=list(combinations(range(10),2))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def catalog_word(row):
    if 'matrix' in row:
        return [row['matrix'][i][j] for i,j in PAIRS]
    points=row['points']
    def color(i,j):
        x=points[i][0]-points[j][0]
        y=points[i][1]-points[j][1]
        return row['palette'].index(x*x+x*y+y*y)+1
    return [color(i,j) for i,j in PAIRS]

def main():
    sources=[HERE.parent/'ten_point_cores/reconstructed.json',HERE.parent/'nine_card_gluing/validated_field10.jsonl']
    words=[catalog_word(r) for r in json.loads(sources[0].read_text())]
    words += [[j+1 for j in json.loads(line)['key']] for line in sources[1].read_text().splitlines()]
    assert len(set(map(tuple,words)))==len(words)==228
    source=HERE/'BisectorPatterns.lean'
    manifest=HERE/'bisector-catalog.json'
    data=json.loads(manifest.read_text())
    assert data['source_sha256']==sha(source)
    assert data['input_sha256']=={str(p.relative_to(HERE.parent)):sha(p) for p in sources}
    entries=re.findall(r'⟨(\[[^\[\]]+\]), (\d+, \d+, \d+, \d+, \d+)⟩',source.read_text())
    embedded=[(ast.literal_eval(w),list(map(int,rest.split(', ')))) for w,rest in entries]
    named_obstructions={226:([3,5],[1,6,9]),227:([3,7],[0,4,6])}
    covered=[]
    for index,word in enumerate(words):
        assert len(word)==45 and min(word)>0
        matrix=[[0]*10 for i in range(10)]
        for pos,(i,j) in enumerate(PAIRS):
            assert pos==i*(19-i)//2+(j-i-1)
            matrix[i][j]=matrix[j][i]=word[pos]
        if index in named_obstructions:
            (a,b),apices=named_obstructions[index]
            assert len({a,b,*apices})==5
            assert all(matrix[u][a]==matrix[u][b] for u in apices)
        for i,j in PAIRS:
            same=[k for k in range(10) if k not in (i,j) and matrix[k][i]==matrix[k][j]]
            if len(same)>=3:
                certificate={'row':index,'word':word,'base':[i,j],'apices':same[:3]}
                assert data['certificates'][len(covered)]==certificate
                assert embedded[len(covered)]==(word,[i,j,*same[:3]])
                covered.append(index)
                break
    assert len(set(covered))==len(embedded)==len(data['certificates'])==203
    labels=['lattice' if i<199 else 'circular' if i<221 else 'additional algebraic' if i<226 else 'last two' for i in covered]
    return {'lean_sha256':sha(source),'catalog_sha256':sha(manifest),'source_tables':data['input_sha256'],'finite_pair_indices':len(PAIRS),'named_special_patterns':named_obstructions,'entries_checked':len(covered),'distinct_literal_words_in_full_catalog':len(set(map(tuple,words))),'types':dict(Counter(labels)),'uncovered_indices':[i for i in range(228) if i not in covered]}
if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
