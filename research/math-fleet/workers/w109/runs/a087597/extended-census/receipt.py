from pathlib import Path
from hashlib import sha256
from math import isqrt
import json

here=Path(__file__).resolve().parent
ceiling=36000000000
old=[tuple(map(int,r.split())) for f in sorted((here.parent/'positive').glob('range-*.txt')) for r in f.read_text().splitlines()]
rows=[]
shards=[]
low=4_000_000_001
for f in sorted(here.glob('range-*.txt')):
    a,b=map(int,f.stem.replace('range-','').split('-'))
    assert a*10**9+1==low
    low=b*10**9+1
    block=[tuple(map(int,r.split())) for r in f.read_text().splitlines()]
    assert all(a*10**9<n<=b*10**9 for n,_,_,_ in block)
    rows.extend(block)
    shards.append({'first':a*10**9+1,'last':b*10**9,'exit':0,'count':len(block),'stdout_sha256':sha256(f.read_bytes()).hexdigest()})
assert low==ceiling+1
for n,m,j,d in rows:
    s=str(m)
    assert 2*m==n*(n+1) and 2*d==j*(j+1)
    assert int(''.join(str(abs(int(x)-int(y))) for x,y in zip(s,s[1:])))==d
allrows=old+rows
assert allrows==sorted(set(allrows))
report={'problem':'oeis-a087597','research_scope':'finite enumeration; infinitude remains open',
        'input_index_range':[0,ceiling],'total':len(allrows),'prior_W109_total':len(old),
        'extended_compiler_command':'g++ -O3 -std=c++17 -Wall -Wextra -Werror search_wide.cpp -o search_wide',
        'extended_source_sha256':sha256((here/'search_wide.cpp').read_bytes()).hexdigest(),
        'extended_command':'./search_wide FIRST LAST','extended_shards':shards,
        'attribution':'Robert Israel published the first 100 terms. Public prior notes of yantisj2 record indices and Lean proofs for terms 101–116. W07 archived terms 101–120 and also the inputs at indices 4447188406, 4714797473, 10629020136. This receipt claims no exclusive priority.'}
(here/'census.json').write_text(json.dumps(report,indent=2)+'\n')
(here/'witnesses.tsv').write_text('ordinal\tinput_index\tinput_triangle\toutput_index\tdigit_difference\n'+''.join(f'{i}\t{n}\t{m}\t{j}\t{d}\n' for i,(n,m,j,d) in enumerate(allrows,1)))
print(report)
