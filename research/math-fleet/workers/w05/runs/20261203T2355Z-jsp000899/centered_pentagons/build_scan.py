"""Derive the centered-pentagon verifier while preserving 64-bit site masks."""
from pathlib import Path
source=(Path(__file__).resolve().parents[1]/'minkowski_pentagons'/'scan.cpp').read_text()
changes=[('#include <bit>','#include <bit>\n#include <bitset>'),('using Mask=uint64_t;','using Mask=uint64_t;\nusing Palette=bitset<128>;'),
('constexpr int N=25;','constexpr int N=36;'),('neighbors[N][64]','neighbors[N][128]'),('fill(c,c+64,0)','fill(c,c+128,0)'),
('bool edge_bound(Mask chosen,Mask candidates,Mask used)','bool edge_bound(Mask chosen,Mask candidates,Palette used)'),('int freq[64]{}','int freq[128]{}'),('if(used&bit(c))','if(used.test(c))'),('budget-count_bits(used)','budget-int(used.count())'),('freq+64,greater<int>()','freq+128,greater<int>()'),
('bool dfs(Mask chosen,Mask candidates,Mask used)','bool dfs(Mask chosen,Mask candidates,Palette used)'),('Mask adds[N]{};','Palette adds[N]{};'),('Mask f=used;','Palette f=used;'),('f|=bit(C[v][first(u)]);','f.set(C[v][first(u)]);'),('if(count_bits(f)>budget)','if(int(f.count())>budget)'),('if(dfs(1,v&~Mask(1),0))','if(dfs(1,v&~Mask(1),Palette{}))'),
('cin>>n>>m;fs.resize(n);','cin>>n>>m;if(n>128)throw length_error("distance-form capacity exceeded");fs.resize(n);')]
for old,new in changes:
    assert source.count(old)==1,old
    source=source.replace(old,new)
print(source,end='')
