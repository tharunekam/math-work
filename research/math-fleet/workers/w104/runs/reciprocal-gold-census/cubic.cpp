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
    U m,low;uint64_t visited=0,off=0;bool initial=true;std::cout<<"{\"degrees\":[";
    while(std::cin>>m>>low){
        if(m%3)continue;
        U g=m/3,Q=1u<<g,q=1u<<m,M=q-1,bak=M;std::vector<U> factors;
        for(U p=2;p*p<=bak;p++)if(bak%p==0){factors.push_back(p);while(bak%p==0)bak/=p;}
        if(bak>1)factors.push_back(bak);U a=1;
        for(;a<q;a++){bool ok=true;for(auto f:factors)if(slowpow(a,M/f,q,low)==1)ok=false;if(ok)break;}
        check(a<q);
        std::vector<U> log(q),exp(2*M);U u=1;
        for(U i=0;i<M;i++){exp[i]=u;log[u]=i;u=mul(u,a,q,low);}check(u==1);
        std::copy(exp.begin(),exp.begin()+M,exp.begin()+M);
        auto mult=[&](U x,U y){return x&&y?exp[log[x]+log[y]]:0u;};
        auto pow=[&](U x,uint64_t d){return x?exp[(log[x]*d)%M]:0u;};
        std::vector<U> k,tr(q),raw(q);
        for(U x=0;x<q;x++){
            if(pow(x,Q)==x){
                k.push_back(x);U v=x;
                for(U i=1;i<g;i++)v=mult(v,v)^x;
                check(v<=1);tr[x]=v;
            }
            raw[pow(x,M-Q-1)^pow(x^1,M-Q-1)]++;
        }
        check(k.size()==Q);U max_ground=0,max_off=0;
        for(U y=0;y<q;y++){
            U z=pow(y,Q),w=pow(z,Q);visited++;
            if(y==z){max_ground=std::max(max_ground,raw[y]);continue;}
            U p=y^z^w,r=mult(y,z)^mult(z,w)^mult(w,y),c=mult(y,mult(z,w));
            U counted=0;
            for(auto S:k){
                U h=S^p;if(!S||!h)continue;
                U h2=mult(h,h),S2=mult(S,S);
                U val=mult(mult(S,S2^c),h2)^mult(mult(r,c),h)^mult(c,c);
                if(val)continue;
                U crit=mult(c,pow(mult(S2,h),M-1));
                if(!tr[crit])counted+=2;
            }
            check(counted==raw[y]&&counted<=10);off++;max_off=std::max(max_off,counted);
        }
        check(max_ground==2*Q+4-(g%2?0:2));
        check(raw[1]==max_ground&&max_off<=max_ground);
        if(!initial)std::cout<<',';initial=false;
        std::cout<<"{\"m\":"<<m<<",\"Q\":"<<Q<<",\"maximum\":"<<max_ground<<",\"nonground_maximum\":"<<max_off<<'}';
    }
    std::cout<<"],\"all_targets\":"<<visited<<",\"quintic_target_checks\":"<<off<<"}\n";
}
