// Exact square tests through a specified input bound on the normalized dense census.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using W=__uint128_t;

template<unsigned M>
std::array<bool,M> table(U a,U b,U c){
    std::array<bool,M> squares{},allowed{};
    for(unsigned i=0;i<M;++i)squares[i*i%M]=true;
    for(unsigned i=0;i<M;++i){
        U A=(a%M*i+1)%M,B=(b%M*i+1)%M,C=(c%M*i+1)%M;
        allowed[i]=squares[A*B*C%M];
    }
    return allowed;
}
bool is_square(W n){
    U r=static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while(W(r+1)*(r+1)<=n)++r;
    while(W(r)*r>n)--r;
    return W(r)*r==n;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U limit=std::stoull(argv[1]);
    if(limit>5000000 || limit==0)return 2;
    U a,b,c;
    while(std::cin>>a>>b>>c){
        if(!a || !(a<b && b<c) || c>5000000 || W(c)*limit+1>4000000000000ULL)return 2;
        const auto R=table<64>(a,b,c);
        const auto S=table<63>(a,b,c);
        const auto T=table<65>(a,b,c);
        const auto L=table<11>(a,b,c);
        const auto E=table<17>(a,b,c);
        auto residue23=table<23>(a,b,c);
        std::cout<<a<<' '<<b<<' '<<c;
        for(U x=1;x<=limit;++x){
            if(!(R[x%64] && S[x%63] && T[x%65] && L[x%11] && E[x%17] && residue23[x%23]))continue;
            if(is_square(W(a*x+1)*(b*x+1)*(c*x+1)))std::cout<<' '<<x;
        }
        std::cout<<'\n';
    }
}
