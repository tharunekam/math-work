#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
using U=unsigned __int128;
using I=std::uint64_t;
static std::string decimal(U n) {
    if (!n) return "0";
    std::string s;
    while(n){s.push_back(char('0'+n%10));n/=10;}
    std::reverse(s.begin(),s.end());return s;
}
static I isqrt(U n) {
    I x=static_cast<I>(std::sqrt(static_cast<long double>(n)));
    while(U(x+1)*(x+1)<=n)++x;
    while(U(x)*x>n)--x;
    return x;
}
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    const I low=std::stoul(argv[1]),high=std::stoul(argv[2]),stride=std::stoul(argv[3]);
    if(low<2||low>high||high>3200||!stride)return 2;
    I checked=0,square_trials=0;
    for(I k=low;k<=high;k+=stride) {
        const I K=k*k;
        for(I x=k+1;x*x<2*K;++x) {
            const I X=x*x,delta=X-K;
            const I ceiling=K*(X-1);
            const I ymax=isqrt((ceiling-1)/delta);
            for(I y=x;y<=ymax;++y){
                ++checked;const I Y=y*y,den=ceiling-delta*Y;
                const U num=U(K-1)*X*Y;
                if(num%den)continue;
                ++square_trials;const U L=num/den;const I l=isqrt(L);
                if(U(l)*l!=L||l<k)continue;
                const U numerator=K+L-1,denominator=K*L;
                std::cout<<"pair "<<k<<' '<<l<<' '<<x<<' '<<y<<' '<<decimal(numerator)<<' '<<decimal(denominator)<<'\n';
            }
        }
    }
    std::cout<<"count "<<low<<' '<<high<<' '<<stride<<' '<<checked<<' '<<square_trials<<std::endl;
}
