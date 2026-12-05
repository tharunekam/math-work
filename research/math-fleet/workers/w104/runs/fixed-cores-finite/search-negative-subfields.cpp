// Search for equal differential outputs in a proper field; applicability is checked by divisibility.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint32_t;
using V=std::uint64_t;
struct K {
    U q,p,N;
    std::vector<U> ex,lg;
    K(unsigned k,U low):q(1u<<k),p(q|low),N(q-1),ex(N),lg(q,q) {
        for(U gen=2;gen<q;++gen){
            U x=1;bool ok=true;
            for(U i=0;i<N;++i){ex[i]=x;x=mul(x,gen);if(x==1&&i+1<N){ok=false;break;}}
            if(!ok)continue;
            if(x!=1)throw std::runtime_error("bad modulus");
            for(U i=0;i<N;++i)lg[ex[i]]=i;
            return;
        }
        throw std::runtime_error("no generator");
    }
    U mul(U x,U y)const {U z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&q)x^=p;}return z;}
    U negpow(U x,U s)const{return x?ex[(N-(V(s)*lg[x])%N)%N]:0;}
};
int main(){
    unsigned k,low,count;
    while(std::cin>>k>>low>>count){
        K f(k,low);std::vector<U>a(f.q),b(f.q),stamp(f.q);
        for(unsigned i=1;i<=count;++i){
            unsigned s;std::cin>>s;
            if(std::gcd(s,f.N)!=1)throw std::runtime_error("nonunit");
            for(U x=0;x<f.q;x+=2){
                U y=f.negpow(x,s)^f.negpow(x^1,s);
                if(stamp[y]!=i){stamp[y]=i;a[y]=x;b[y]=f.q;continue;}
                if(b[y]==f.q){b[y]=x;continue;}
                std::cout<<k<<" "<<s<<" "<<low<<" "<<std::hex<<y<<" "<<a[y]<<" "<<(a[y]^1)<<" "<<b[y]<<" "<<(b[y]^1)<<" "<<x<<" "<<(x^1)<<std::dec<<" 0\n";
                break;
            }
        }
    }
}
