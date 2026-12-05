#include "index_filter.hpp"
#include <fstream>

int main(int argc,char**argv){
    if(argc!=5)return 2;
    unsigned L=std::atoi(argv[1]),M=std::atoi(argv[2]);std::ifstream inp(argv[3]);std::ofstream out(argv[4]);
    std::vector<bool> prime(M+1,true);prime[0]=prime[1]=false;
    for(unsigned i=2;i*i<=M;++i)if(prime[i])for(unsigned j=i*i;j<=M;j+=i)prime[j]=false;
    std::set<unsigned> mods{64,81,125,49,121,169,27,25,16,8,4,9};
    for(unsigned i=2;i<=M;++i)if(prime[i])mods.insert(i);
    std::vector<Filter> fs;
    for(unsigned p:mods){Filter f(p,L);if(!f.orbit.empty())fs.push_back(std::move(f));}
    out<<"{\"period\":"<<L<<",\"accepted_moduli\":"<<fs.size()<<",\"residues\":[";
    unsigned x,g;bool sep=false;
    while(inp>>x>>g){
        if(L%g!=0)return 3;
        unsigned count=0,div=L;
        for(unsigned n=0;n<L;n+=g){
            bool ok=true;
            for(const auto& f:fs)if(!f.accepts(f.orbit[n%f.orbit.size()],x)){ok=false;break;}
            if(ok){++count;div=std::gcd(div,n);}
        }
        if(sep)out<<",";out<<"["<<x<<","<<count<<","<<div<<"]";sep=true;
    }
    out<<"]}\n";
}
