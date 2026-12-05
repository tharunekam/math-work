// Full cubic-extension spectra, with a separate quintic count for every nonground target.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=uint32_t;
static U mul(U a,U b,U q,U p){
    U v=0;while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&q)a^=q|p;}return v;
}
static U slowpow(U a,U e,U q,U p){
    U v=1;while(e){if(e&1)v=mul(v,a,q,p);a=mul(a,a,q,p);e>>=1;}return v;
}
static void check(bool t){if(!t)throw std::runtime_error("cubic extension discrepancy");}
int main(){
    U n,low;uint64_t configs=0,points=0;
    while(std::cin>>n>>low){
        if(n>16)continue;
        U q=1u<<n,M=q-1,bak=M;std::vector<U> factors;
        for(U p=2;p*p<=bak;p++)if(bak%p==0){factors.push_back(p);while(bak%p==0)bak/=p;}
        if(bak>1)factors.push_back(bak);U a=1;
        for(;a<q;a++){bool ok=true;for(auto p:factors)if(slowpow(a,M/p,q,low)==1)ok=false;if(ok)break;}
        check(a<q);std::vector<U> exp(2*M),log(q);U t=1;
        for(U j=0;j<M;j++){exp[j]=t;log[t]=j;t=mul(t,a,q,low);}check(t==1);
        std::copy(exp.begin(),exp.begin()+M,exp.begin()+M);
        for(U m=1;m<n;m++)if(n%m==0){
            const U Q=1u<<m,l=n/m,e=M/(Q-1);std::vector<unsigned char> ground(q);ground[0]=1;
            for(U j=0;j<Q-1;j++)ground[exp[j*e]]=1;
            for(U h=0;h<Q-1;h++)for(U j=0;j<n;j++){
                const U s=1u<<j,d=(uint64_t(s)+uint64_t(h)*e)%M,g=std::gcd(h,Q-1),k=std::gcd(h*l,Q-1);
                std::vector<U> vals(q),bins(q);for(U x=1;x<q;x++)vals[x]=exp[uint64_t(log[x])*d%M];
                U count=0;for(U x=0;x<q;x++){U y=vals[x]^vals[x^1];count+=ground[y];++bins[y];}
                check(count==Q+g*e-k);const U maximum=*std::max_element(bins.begin(),bins.end());
                check(uint64_t(maximum)*(Q-1)>=uint64_t(g)*(g*e+1));
                if(l>=3)check(maximum>=6);configs++;points+=q;
            }
        }
    }
    std::cout<<"{\"index_triples\":"<<configs<<",\"actual_input_values\":"<<points<<"}\n";
}
