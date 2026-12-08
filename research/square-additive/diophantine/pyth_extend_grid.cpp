// Extend a square-legged four-by-five rectangle from any of its four fixed positive legs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using Word=std::uint64_t;
struct Ratio{mpz_class n,d;};
struct Chart{unsigned id;std::array<Ratio,3> r;};
constexpr std::array<int,13> primes={31,37,41,43,47,53,59,61,67,71,73,79,83};
struct Mask{int p;std::vector<unsigned> inv;std::vector<Word> allowed;};
void run(const std::vector<Chart>& charts,unsigned height) {
    std::vector<Mask> masks;
    for(int p:primes){
        Mask mod{p,std::vector<unsigned>(p),std::vector<Word>(p)};mod.inv[1]=1;
        for(int i=2;i<p;++i)mod.inv[i]=p-p/i*mod.inv[p%i]%p;
        std::vector<bool> square(p);
        for(int i=0;i<p;++i)square[i*i%p]=true;
        for(unsigned j=0;j<charts.size();++j)for(int t=0;t<p;++t){
            bool ok=true;
            for(auto& r:charts[j].r){
                int a=mpz_fdiv_ui(r.n.get_mpz_t(),p)*t%p,b=mpz_fdiv_ui(r.d.get_mpz_t(),p);
                if(!square[(a*a+b*b)%p]){ok=false;break;}
            }
            if(ok)mod.allowed[t]|=Word(1)<<j;
        }
        masks.push_back(std::move(mod));
    }
    const Word active=charts.size()==64?~Word(0):(Word(1)<<charts.size())-1;
    Word candidates=0,exact=0,hits=0;
    auto check=[&](Word n,Word d){
        ++candidates;Word left=active;
        for(auto& mod:masks){
            const unsigned div=d%mod.p;
            if(div)left&=mod.allowed[n%mod.p*mod.inv[div]%mod.p];
            if(!left)break;
        }
        while(left){
            const unsigned j=__builtin_ctzll(left);left&=left-1;++exact;bool ok=true;
            for(auto& r:charts[j].r){
                const mpz_class a=r.n*n,b=r.d*d,v=a*a+b*b;
                if(!mpz_perfect_square_p(v.get_mpz_t())){ok=false;break;}
            }
            if(ok){++hits;std::cout<<"hit "<<charts[j].id<<" "<<n<<" "<<d<<std::endl;}
        }
    };
    for(unsigned m=2;m<=height;++m)for(unsigned v=1+(m%2);v<m;v+=2)if(std::gcd(m,v)==1){
        Word a=Word(m-v)*(m+v),b=2ULL*m*v;
        check(a,b);check(b,a);
    }
    std::cout<<"block "<<charts.front().id<<" "<<charts.size()<<" "<<candidates<<" "<<exact<<" "<<hits<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    unsigned h=std::stoul(argv[1]);if(h<2||h>1000000)return 3;
    std::vector<Chart> all;Chart c;
    while(std::cin>>c.id){
        for(auto& r:c.r)if(!(std::cin>>r.n>>r.d)||r.n<=0||r.d<=0)return 4;
        all.push_back(c);
    }
    for(std::size_t i=0;i<all.size();i+=64)run(std::vector<Chart>(all.begin()+i,all.begin()+std::min(i+64,all.size())),h);
}
