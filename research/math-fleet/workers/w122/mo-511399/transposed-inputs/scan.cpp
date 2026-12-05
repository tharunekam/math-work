#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
struct Prime {
    unsigned modulus;
    std::vector<unsigned char> square;
};
std::vector<Prime> local_primes(){
    std::vector<Prime> all;
    for(unsigned p=2053;p<=5500;++p){
        bool prime=true;
        for(unsigned d=2;d*d<=p;++d)if(p%d==0){prime=false;break;}
        if(!prime)continue;
        Prime item{p,std::vector<unsigned char>(p,0)};
        for(unsigned k=1;k<p;++k)item.square[k*k%p]=1;
        all.push_back(std::move(item));
    }
    return all;
}
std::vector<U> read(const char* name){
    std::ifstream input(name);if(!input)throw std::runtime_error(name);
    std::vector<U> out;U n;
    while(input>>n)out.push_back(n);
    return out;
}
int main(){
    const auto coeff=read("coefficients.txt"), inputs=read("inputs.txt");
    const auto primes=local_primes();
    unsigned N=coeff.size(),size=1;
    while(size<3*N)size*=2;
    std::vector<U> sig(N),keys(size);std::vector<int> head(size),next(N);
    std::vector<std::vector<unsigned>> residues(primes.size(),std::vector<unsigned>(N));
    for(size_t j=0;j<primes.size();++j)for(unsigned i=0;i<N;++i)residues[j][i]=coeff[i]%primes[j].modulus;
    U output=0;unsigned completed=0;
    for(U x:inputs){
        std::fill(sig.begin(),sig.end(),0);unsigned used=0;
        for(size_t q=0;q<primes.size()&&used<64;++q){
            const auto& p=primes[q];unsigned v=x%p.modulus;if(!v)continue;
            const auto& residues_q=residues[q];bool divides=false;
            for(auto r:residues_q)if((1+v*r)%p.modulus==0){divides=true;break;}
            if(divides)continue;
            for(unsigned i=0;i<N;++i)
                sig[i]|=U(!p.square[(1+v*residues_q[i])%p.modulus])<<used;
            ++used;
        }
        if(used!=64)throw std::runtime_error("insufficient admissible primes");
        std::fill(head.begin(),head.end(),-1);
        auto slot=[&](U v){
            unsigned i=unsigned(v^(v>>32))&(size-1);
            while(head[i]>=0&&keys[i]!=v)i=(i+1)&(size-1);
            return i;
        };
        for(unsigned k=0;k<N;++k){
            for(unsigned j=0;j<k;++j){
                int i=head[slot(sig[j]^sig[k])];
                for(;i>=0;i=next[i])if(unsigned(i)<j){
                    std::cout<<x<<' '<<coeff[i]<<' '<<coeff[j]<<' '<<coeff[k]<<'\n';++output;
                }
            }
            unsigned key=slot(sig[k]);next[k]=head[key];head[key]=k;keys[key]=sig[k];
        }
        ++completed;
    }
    std::cerr<<"coefficient_pool "<<N<<" inputs "<<completed<<" modular_matches "<<output<<"\n";
}
