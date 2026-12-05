#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>
using U=unsigned long;
using Z=mpz_class;

Z minimalNegative(U d,const Z& modulus){
    U r=std::sqrt((long double)d);while((r+1)*(r+1)<=d)++r;while(r*r>d)--r;
    U p=0,q=1,a=r,len=0;Z prev=0,curr=1;
    for(;;){
        Z h=a*curr+prev;if(h>=modulus)h%=modulus;prev=curr;curr=h;++len;
        p=a*q-p;q=(d-p*p)/q;a=(r+p)/q;
        if(q==1)return len%2?Z(h+modulus):Z(0);
    }
}

int main(int argc,char**argv){
    if(argc!=4)return 2;
    U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]),limit=std::stoul(argv[3]);
    if(!lo||lo>hi||hi>1000000||limit>2000||limit<3)return 2;
    std::vector<U> primes;std::vector<bool> comp(std::max(hi+2,limit+1));
    for(U n=2;n<comp.size();++n)if(!comp[n]){
        primes.push_back(n);for(U j=n*n;j<comp.size();j+=n)comp[j]=true;
    }
    std::vector<U> mods={16,9,32,25,27,64,49,81,121,125,128,169,243,256};
    for(auto n:primes)if(n>2&&n<=limit)mods.push_back(n);
    Z modulus=1;for(U m:mods)mpz_lcm_ui(modulus.get_mpz_t(),modulus.get_mpz_t(),m);
    std::vector<std::vector<bool>> squares;
    for(U m:mods){std::vector<bool> s(m);for(U n=0;n<m;++n)s[n*n%m]=true;squares.push_back(s);}
    std::vector<U> grids={2520,72072,27720,120120,144144,52416,114240,65520};
    std::map<U,Z> cache;U fibers=0,negativeEmpty=0,blocked=0,unresolved=0,fullA=0;
    for(U a=lo;a<=hi;++a){
        if(cache.size()>6000)cache.clear();
        U t=a*a+1;std::vector<std::pair<U,U>> fac;
        for(auto p:primes){
            if(p*p>t)break;
            if(t%p==0){U v=0;do{t/=p;++v;}while(t%p==0);fac.push_back({p,v});}
        }
        if(t>1)fac.push_back({t,1});
        bool solved=true;
        for(U bits=1;bits<(U(1)<<fac.size());++bits){
            U e=1,k=1;for(U i=0;i<fac.size();++i){
                U sel=(bits>>i)&1;if(sel)e*=fac[i].first;if(sel!=(fac[i].second%2))k*=fac[i].first;
            }
            ++fibers;
            auto it=cache.find(e);if(it==cache.end())it=cache.emplace(e,minimalNegative(e,modulus)).first;
            if(it->second==0){++negativeEmpty;continue;}
            bool eliminated=false;
            for(U M:grids){
                std::vector<U> alive(M);std::iota(alive.begin(),alive.end(),0);
                for(U z=0;z<mods.size()&&!alive.empty();++z){
                    U m=mods[z],h=mpz_fdiv_ui(it->second.get_mpz_t(),m),trace=(4*h*h+2)%m;
                    U u=(m-h)%m,v=h,period=0;std::vector<unsigned> allowed;
                    do{
                        allowed.push_back(squares[z][(k%m)*(1+(a%m)*v)%m]);
                        U nv=(trace*v+m-u)%m;u=v;v=nv;++period;
                    }while(u!=(m-h)%m||v!=h);
                    U g=std::gcd(M,period);std::vector<bool> mask(g);
                    for(U j=0;j<period;++j)if(allowed[j])mask[j%g]=true;
                    if(std::all_of(mask.begin(),mask.end(),[](bool x){return x;}))continue;
                    alive.erase(std::remove_if(alive.begin(),alive.end(),[&](U j){return !mask[j%g];}),alive.end());
                }
                if(alive.empty()){eliminated=true;break;}
            }
            if(eliminated)++blocked;
            else {++unresolved;solved=false;std::cout<<a<<" "<<e<<" "<<k<<"\n";}
        }
        fullA+=solved;
    }
    std::cerr<<"range "<<lo<<" "<<hi<<" fibers "<<fibers<<" negative-Pell-empty "<<negativeEmpty
             <<" period-obstructed "<<blocked<<" unresolved "<<unresolved<<" complete-A "<<fullA<<"\n";
}
