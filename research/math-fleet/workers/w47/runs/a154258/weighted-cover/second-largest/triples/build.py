"""Construct an integer weighted-cover verifier whose rows contain Fibonacci triples."""
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
def patch(old,new):
    global text
    assert text.count(old)==1,old
    text = text.replace(old,new)
patch('using Row=vector<unsigned short>;', '''
struct Triple {
    unsigned short a,b,c;
    bool hit(int r) const { return a==r || b==r || c==r; }
};
using Row=vector<Triple>;''')
patch('vector<int> primes;', 'vector<int> primes, steps;\nuint64_t node_limit;')
patch('    ++nodes;', '    ++nodes;\n    if(nodes>node_limit)throw runtime_error("node budget exceeded");')
patch('for(int t=0;t<size;++t)hist[res[alive[t]]]+=weights[t];', '''for(int t=0;t<size;++t){
                auto [a,b,c]=res[alive[t]];
                hist[a]+=weights[t];
                if(b!=a)hist[b]+=weights[t];
                if(c!=a && c!=b)hist[c]+=weights[t];
            }''')
patch('(res[alive[t]]==peak)', 'res[alive[t]].hit(peak)')
patch('if(residues[j][i]!=r)', 'if(!residues[j][i].hit(r))')
patch('if(argc!=7)return 2;', 'if(argc!=8)return 2;\n    node_limit=stoull(argv[7]);')
patch('int p; ifstream in(file);while(in>>p){if(p<3||p>=max_prime)return 2;primes.push_back(p);}', 'int p,d; ifstream in(file);while(in>>p>>d){if(p<3||p>=max_prime || d<0)return 2;primes.push_back(p);steps.push_back(d);}')
patch('    for(int q:primes){', '    for(unsigned j=0;j<primes.size();++j){\n        int q=primes[j],d=steps[j];')
patch('for(auto [s,t]:pairs){int b=f[t%f.size()];v.push_back((f[s%f.size()]+b*b)%q);}', '''if(d>=int(f.size()))return 2;
        for(auto [s,t]:pairs){
            int square=f[t%f.size()]*f[t%f.size()]%q;
            auto at=[&](int k){return static_cast<unsigned short>((f[(s+k*d)%f.size()]+square)%q);};
            v.push_back({at(0),at(1),at(2)});
        }''')
Path(sys.argv[2]).write_text(text)
