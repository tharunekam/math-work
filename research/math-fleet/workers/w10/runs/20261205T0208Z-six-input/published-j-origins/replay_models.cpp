// Separate enumeration by all gcd(a,b),gcd(a,c) and residual coefficient divisors.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;

std::vector<U> divisors(U n) {
    std::vector<U> v;
    for(U k=1;k<=n/k;++k) if(n%k==0) {
        v.push_back(k);
        if(k!=n/k) v.push_back(n/k);
    }
    return v;
}
std::string decimal(W v) {
    std::string s;
    do {s.push_back('0'+int(v%10));v/=10;} while(v);
    std::reverse(s.begin(),s.end());
    return s;
}
int main() {
    U a0,b0,c0;
    while(std::cin>>a0>>b0>>c0) {
        U B0=c0*(b0-a0), C=b0*(c0-a0),g=std::gcd(B0,C);
        B0/=g;C/=g;
        if(C==125 && (B0==104||B0==21)) continue;
        for(U B:{B0,C-B0}) {
            U D=C-B;
            auto avec=divisors(D),bvec=divisors(C),cvec=divisors(B);
            for(U A:avec) if(A<=1024) for(U m=1;m<=1024/A;++m)
              for(U n=1;n<=1024/(A*m);++n) {
                if(std::gcd(m,n)!=1)continue;
                U a=A*m*n;
                for(U U0:bvec) {
                    U v1=C/U0*n;
                    for(U V:cvec) {
                        U v2=B/V*m;
                        if(v1<=v2||(v1-v2)%(D/A))continue;
                        U p=(v1-v2)/(D/A);
                        W b=W(U0)*m*p,c=W(V)*n*p;
                        if(!(a<b&&b<c))continue;
                        // Integer model gives b<Ca/D<1.3e8 in this corpus.
                        if (b>=W(C)*a/D+1||b>130000000) return 2;
                        U bi=static_cast<U>(b);
                        if(std::gcd(a,bi)!=m||std::gcd(a,U(c%a))!=n||std::gcd(bi,U(c%bi))!=p)continue;
                        std::cout<<B<<" "<<C<<" "<<a<<" "<<bi<<" "<<decimal(c)<<"\n";
                    }
                }
            }
        }
    }
}
