"""Adapt the integer weighted-cover checker to rows with up to five residues."""
from pathlib import Path
import sys

source=Path(sys.argv[1]).read_text()
def replace(old,new):
    global source
    assert source.count(old)==1, old
    source=source.replace(old,new)
replace('using Row=vector<unsigned short>;', '''struct Pattern {
    array<unsigned short,5> bins{};
    unsigned char count=0;
    bool hit(int r) const {for(int k=0;k<count;++k)if(bins[k]==r)return true;return false;}
    void add(int r){if(!hit(r))bins[count++]=r;}
};
using Row=vector<Pattern>;''')
replace('vector<int> primes;', 'vector<int> primes, strides;\nuint64_t node_limit;')
replace('    ++nodes;', '    if(++nodes>node_limit)throw runtime_error("node limit");')
replace('for(int t=0;t<size;++t)hist[res[alive[t]]]+=weights[t];', '''for(int t=0;t<size;++t){
                const auto& cell=res[alive[t]];
                for(int k=0;k<cell.count;++k)hist[cell.bins[k]]+=weights[t];
            }''')
replace('(res[alive[t]]==peak)','res[alive[t]].hit(peak)')
replace('if(residues[j][i]!=r)','if(!residues[j][i].hit(r))')
replace('if(argc!=7)return 2;','if(argc!=8)return 2; node_limit=stoull(argv[7]);')
replace('int p; ifstream in(file);while(in>>p){if(p<3||p>=max_prime)return 2;primes.push_back(p);}',
        'int p,D; ifstream in(file);while(in>>p>>D){if(p<3||p>=max_prime||D<0)return 2;primes.push_back(p);strides.push_back(D);}')
replace('    for(int q:primes){','    for(unsigned column=0;column<primes.size();++column){\n        int q=primes[column],D=strides[column];')
replace('for(auto [s,t]:pairs){int b=f[t%f.size()];v.push_back((f[s%f.size()]+b*b)%q);}', '''if(D>=int(f.size()))return 2;
        for(auto [s,t]:pairs){
            Pattern cell;int b=f[t%f.size()];
            for(int k=0;k<5;++k)cell.add((f[(s+k*D)%f.size()]+b*b)%q);
            v.push_back(cell);
        }''')
Path(sys.argv[2]).write_text(source)
