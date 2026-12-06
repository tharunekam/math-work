#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using U=std::uint64_t;
using B=unsigned __int128;
struct Element { U c,x; };
Element times(Element s, Element t, U p) {
    const B z=B(s.x)*t.x;
    return {U((B(s.c)*t.c+z)%p), U((B(s.c)*t.x+B(s.x)*t.c+z)%p)};
}
bool identity(U n,U p) {
    Element product{1,0},power{0,1};
    while(n){
        if(n%2) product=times(product,power,p);
        n/=2;
        if(n) power=times(power,power,p);
    }
    return product.c==1 && product.x==0;
}
int main(int argc,char**argv) {
    if(argc!=5) throw std::runtime_error("expected first q, largest q, maximum ternary exponent and cutoff multiplier");
    const U first=std::stoull(argv[1]),last=std::stoull(argv[2]),K=std::stoull(argv[3]),C=std::stoull(argv[4]);
    if(first<5||last>10000||last<first||K>25||C<1)throw std::runtime_error("bad parameters");
    std::vector<U> small;for(U d=2;d<1000;d++){
        bool prime=true;for(U t=2;t*t<=d;t++)if(d%t==0){prime=false;break;}
        if(prime)small.push_back(d);
    }
    for(U q=first;q<=last;q++){
        bool prime=true;for(U d=2;d*d<=q;d++)if(q%d==0){prime=false;break;}
        if(!prime)continue;
        for(U exponent=1,power=q; power<(U(1)<<31);exponent++,power*=q) {
        for(U a:{1,2}){
            U h=a*power;
            for(U k=0;k<=K;k++,h*=3){
                if(B(h)*C>=(B(1)<<62))break;
                const U T=2*h,L=C*h;
                std::set<U> positive;U attempts=0,checked=0;
                for(int sign:{-1,1}){
                    const U step=(sign<0?h:2*h),n=(sign<0?(L+1)/step:(L-1)/step);
                    std::vector<bool> keep(n+1,true);
                    for(U r:small){
                        U rem=step%r;if(!rem)continue;
                        U i=1;while((i*rem+r+sign)%r)++i;
                        for(;i<=n;i+=r)if((sign<0?i*step-1:i*step+1)!=r)keep[i]=false;
                    }
                    for(U i=1;i<=n;i++){
                        ++attempts;if(!keep[i])continue;++checked;
                        const U p=sign<0?i*step-1:i*step+1;
                        if(!identity(T,p))continue;
                        bool exact=true;
                        for(U d:{U(2),U(3),q})if(T%d==0&&identity(T/d,p)){exact=false;break;}
                        if(exact)positive.insert(p);
                    }
                }
                std::cout<<q<<" "<<exponent<<" "<<a<<" "<<k<<" "<<h<<" "<<L<<" "<<attempts<<" "<<checked;
                for(U p:positive)std::cout<<" "<<p;
                std::cout<<"\n";
            }
        }
        }
    }
}
