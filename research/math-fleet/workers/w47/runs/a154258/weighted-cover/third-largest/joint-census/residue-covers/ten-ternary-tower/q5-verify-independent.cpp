#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
using Pair=std::array<U,2>;
Pair multiply(Pair a,Pair b,U p) {
    // Coefficients of I,Q for Q^2 = Q+I.
    const W cross=W(a[1])*b[1];
    return {U((W(a[0])*b[0]+cross)%p),U((W(a[0])*b[1]+W(a[1])*b[0]+cross)%p)};
}
bool one(U n,U p) {
    Pair r{1,0},q{0,1};
    while(n){if(n&1)r=multiply(r,q,p);n>>=1;if(n)q=multiply(q,q,p);}
    return r==Pair{1,0};
}
int main() {
    U b,j,h,limit;
    while(std::cin>>b>>j>>h>>limit) {
        if(b!=1 && b!=2 && b!=5 && b!=10) throw std::runtime_error("invalid scale");
        U expect=b;for(U i=0;i<=j;i++)expect*=3;
        if(h!=expect || limit!=100000*h || j<10 || j>25)throw std::runtime_error("period input");
        const U T=2*h;std::vector<U> result;
        for(int sign : {-1,1}) {
            const U step=sign==1?2*h:h;
            const U last=sign==1?(limit-1)/step:(limit+1)/step;
            std::vector<bool> possible(last+1,true);
            for(U divisor=2;divisor<1000;++divisor) {
                // Find the first divisible term, then strike its arithmetic progression.
                if(std::gcd(divisor,step)!=1)continue;
                U k=0;while((k*(step%divisor)+divisor+sign)%divisor)++k;
                for(;k<=last;k+=divisor)possible[k]=false;
            }
            for(U k=1;k<=last;++k)if(possible[k]) {
                const U p=sign==1?k*step+1:k*step-1;
                if(!one(T,p))continue;
                bool primitive=true;
                for(U divisor:{2,3,5})if(T%divisor==0 && one(T/divisor,p))primitive=false;
                if(primitive)result.push_back(p);
            }
        }
        std::cout<<b<<" "<<j;for(U p:result)std::cout<<" "<<p;std::cout<<"\n";
    }
}
