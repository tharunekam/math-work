// Independent whole-field census of x^(1+2^k(2^m+1)), with a maximal fiber.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = std::uint32_t;
using V = std::uint64_t;

U multiply(U x, U y, U high, U modulus) {
    U result=0;
    while(y) {
        if(y&1)result^=x;
        y>>=1; x<<=1;
        if(x&high)x^=modulus;
    }
    return result;
}

U power(U x, U e, U high, U polynomial) {
    U y=1;
    while(e) {
        if(e&1)y=multiply(y,x,high,polynomial);
        e>>=1; x=multiply(x,x,high,polynomial);
    }
    return y;
}

int main() {
    std::cout<<"m,k,exponent,permutation,uniformity,polynomial,output,x0,x1,x2\n";
    for(U m=1;m<=12;++m) {
        U q=1u<<m, Q=q*q, order=Q-1;
        std::vector<U> prime;
        U remainder=order;
        for(U i=2;i<=remainder/i;++i)if(!(remainder%i)) {
            prime.push_back(i);
            do {remainder/=i;} while(!(remainder%i));
        }
        if(remainder>1)prime.push_back(remainder);
        U poly=Q|1;
        for(;;poly+=2) {
            if(power(2,order,Q,poly)!=1)continue;
            bool primitive=true;
            for(U p:prime)if(power(2,order/p,Q,poly)==1)primitive=false;
            if(primitive)break;
        }
        std::vector<U> value(Q);
        std::vector<std::uint16_t> count(Q);
        for(U k=0;k<m;++k) {
            U d=1+(1u<<k)*(q+1);
            U gd=power(2,d,Q,poly);
            U bytes[3][256]{};
            for(U j=0;j<3;++j)for(U i=0;i<256;++i)
                if((i<<(8*j))<Q)bytes[j][i]=multiply(i<<(8*j),gd,Q,poly);
            U x=1,y=1;
            for(U i=0;i<order;++i) {
                value[x]=y;
                x<<=1; if(x&Q)x^=poly;
                y=bytes[0][y&255]^bytes[1][(y>>8)&255]^bytes[2][y>>16];
            }
            if(x!=1||y!=1)throw std::runtime_error("cycle closure failed");
            std::fill(count.begin(),count.end(),0);
            for(U u=0;u<Q;u+=2) {
                auto &slot=count[value[u]^value[u+1]];
                if(slot==65535)throw std::runtime_error("counter overflow");
                ++slot;
            }
            auto peak=std::max_element(count.begin(),count.end());
            U max=2*(*peak), out=peak-count.begin();
            std::cout<<m<<','<<k<<','<<d<<','<<(std::gcd(d,order)==1)<<','<<max<<','<<poly<<','<<out;
            U roots=0;
            for(U x=0;x<Q && roots<3;x+=2)if((value[x]^value[x+1])==out) {
                if((power(x,d,Q,poly)^power(x+1,d,Q,poly))!=out)throw std::runtime_error("witness");
                std::cout<<','<<x; ++roots;
            }
            for(;roots<3;++roots)std::cout<<',';
            std::cout<<std::endl;
        }
    }
}
