#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using U = std::uint64_t;
constexpr int primes[] = {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107};
struct Local {
    int p;
    std::vector<int> value, character;
    std::array<std::vector<U>,2> blocks;
    Local(int p, U u, U v, U w):p(p),value(p),character(p,-1){
        character[0]=0;
        for(int j=1;j<p;++j)character[j*j%p]=1;
        for(int j=0;j<p;++j) {
            U product=j;
            for(U x:{u,v,w})product=product*(1+j*(x%p))%p;
            value[j]=character[product];
        }
    }
    void prepare_blocks(){
        if(!blocks[0].empty())return;
        for(int k=0;k<2;++k){
            int sign=k?1:-1;
            blocks[k].resize(p);
            for(int residue=0;residue<p;++residue){
                U bits=0;
                for(int j=0;j<64;++j)if(sign*value[(residue+j)%p]>=0)bits|=U(1)<<j;
                blocks[k][residue]=bits;
            }
        }
    }
};
int main(){
    U a,l,r,u,v,w,pu=0,pv=0,pw=0,intervals=0,scanned=0,tests=0,passed=0;
    std::vector<Local> sieve;
    while(std::cin>>u>>v>>w>>a>>l>>r){
        if(pu!=u || pv!=v || pw!=w){
            sieve.clear();
            for(int p:primes)sieve.emplace_back(p,u,v,w);
            pu=u;pv=v;pw=w;
        }
        std::vector<std::pair<int,const std::vector<int>*>> masks;
        for(const auto& s:sieve){
            int z=s.value[a%s.p];if(z)masks.push_back({z,&s.value});
        }
        ++intervals;scanned+=r-l;
        if(r-l>=2048){
            std::vector<const std::vector<U>*> block_masks;
            for(auto& local:sieve){
                int sign=local.value[a%local.p];
                if(sign){
                    local.prepare_blocks();
                    block_masks.push_back(&local.blocks[sign>0]);
                }
            }
            for(;r-l>=64;l+=64){
                U bits=~U(0);
                for(auto mask:block_masks){
                    bits&=(*mask)[l%mask->size()];
                    if(!bits)break;
                }
                while(bits){
                    U b=l+__builtin_ctzll(bits);bits&=bits-1;
                    ++tests;++passed;std::cout<<u<<' '<<v<<' '<<w<<' '<<a<<' '<<b<<'\n';
                }
            }
        }
        for(U b=l;b<r;++b){
            bool pass=true;
            for(auto [z,mask]:masks)
                if(z*(*mask)[b%mask->size()]<0){pass=false;break;}
            if(!pass)continue;
            ++tests;
            {++passed;std::cout<<u<<' '<<v<<' '<<w<<' '<<a<<' '<<b<<'\n';}
        }
    }
    std::cerr<<"intervals "<<intervals<<" coefficient_pairs "<<scanned<< " modular_survivors "<<tests<<" emitted "<<passed<<"\n";
}
