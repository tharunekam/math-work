"""Replay each published growth witness down the real C++ branch conditions as a positive test."""
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
caps=dict(tuple(map(int,l.split())) for l in (base/'targets.tsv').read_text().splitlines())
sets={1:[1],2:[1,2],3:[1,2,3]}
for n,k,body in re.findall(r'a\((\d+)\)\s*=\s*(\d+)\s+from\s*\{([^}]+)\}',(base.parent/'lower/cariboni-witnesses.txt').read_text()):
    n,k=int(n),int(k)
    if n>90:continue
    pts=[int(s) for s in re.findall(r'\d+',body)]
    assert len(pts)==len(set(pts))==k==caps[n] and min(pts)>=1 and max(pts)<=n
    assert all(not all(a+j*d in pts for j in range(4)) for a in pts for d in range(1,(n-a)//3+1)),n
    sets[n]=sorted(pts)
grows=[n for n in range(2,91) if caps[n]>caps[n-1]]
source=(base/'split.cpp').read_text()
hook='''        if (!candidates) {++stats.ruled_by_domain;return;}'''
assert source.count(hook)==1
source=source.replace('struct Search {','static std::array<int, 92> selected_path{};\nstruct Search {')
source=source.replace(hook,'''        if constexpr (narrow) candidates &= static_cast<U64>(bit(selected_path[i]) >> origin);
        else candidates &= bit(selected_path[i]);
'''+hook)
source='#define FOUR_TERM_SEARCH_LIBRARY\n'+source
source+=r"""
int main(int argc,char**argv){
    std::ifstream caps(argv[1]),test(argv[2]); Row values{};int i,v;
    while(caps>>i>>v)values[i]=v;
    int n,k;
    while(test>>n>>k){
        for(int r=0;r<k;++r)test>>selected_path[r];
        Search s(n,k,values,1);
        s.prefix_depth=1;s.prefix[1]=selected_path[1];
        s.solve(bit(n-1));
        Mask expected=0;for(int r=0;r<k;++r)expected|=bit(selected_path[r]);
        if(s.stats.solutions!=1 || s.witness!=expected){std::cerr<<n<<'\n';return 1;}
    }
    return 0;
}
"""
with tempfile.TemporaryDirectory() as d:
    folder=Path(d)
    (folder/'test.cpp').write_text(source)
    rows=[]
    for n in grows:
        q=[x-1 for x in sets[n]]
        assert q[0]==0 and q[-1]==n-1
        mirror=[n-1-x for x in reversed(q)]
        q=min(q,mirror)
        rows.append(' '.join(map(str,[n,len(q),*q])))
    (folder/'paths').write_text('\n'.join(rows)+'\n')
    subprocess.run(['g++','-std=c++20','-O2','-pipe','-march=native',str(folder/'test.cpp'),'-o',str(folder/'test')],check=True)
    subprocess.run([str(folder/'test'),str(base/'targets.tsv'),str(folder/'paths')],check=True)
print(json.dumps({'validated_published_lower_sets':len([k for k in sets if 5<=k<=90]),
    'growth_witnesses_accepted_by_actual_split_search':grows,
    'largest_verified_cardinality':max(caps[n] for n in grows),
    'scope':'The test forces each true witness in turn and checks that rank pruning preserves it.'},indent=2))
