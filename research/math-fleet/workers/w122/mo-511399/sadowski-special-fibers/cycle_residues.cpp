#include <gmpxx.h>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Nat = std::uint64_t;
struct State {
    Nat p, q;
    bool operator==(const State &other) const { return p==other.p && q==other.q; }
};
struct Hash {
    std::size_t operator()(const State &a) const {
        return a.p*11400714819323198485ull + a.q*1442695040888963407ull;
    }
};
using Matrix = std::array<mpz_class,4>;
Matrix compose(const Matrix &a,const Matrix &b,const mpz_class &m) {
    return {(a[0]*b[0]+a[1]*b[2])%m,(a[0]*b[1]+a[1]*b[3])%m,
            (a[2]*b[0]+a[3]*b[2])%m,(a[2]*b[1]+a[3]*b[3])%m};
}
void output(char kind,Nat p,Nat q,Nat n,const Matrix &r) {
    std::cout<<kind<<" "<<p<<" "<<q<<" "<<n;
    for(const auto &z:r)std::cout<<" "<<z;
    std::cout<<"\n";
}
int main() {
    Nat D,cap,h,nq;
    mpz_class mod;
    if(!(std::cin>>D>>h>>mod>>cap>>nq)||h*h>=D||(__uint128_t)(h+1)*(h+1)<=D||mod<2)return 2;
    std::unordered_map<State,bool,Hash> target;
    std::array<bool,65536> filter{};
    for(Nat i=0;i<nq;i++) {
        State s;if(!(std::cin>>s.p>>s.q))return 3;
        target.emplace(s,false);filter[Hash{}(s)&65535]=true;
    }
    const Matrix id{1,0,0,1};Matrix prefix=id,block=id;
    Nat p=h,q=1,count=0,used=0;
    do {
        State s{p,q};
        if(filter[Hash{}(s)&65535]) {
            auto it=target.find(s);
            if(it!=target.end()) {
                if(it->second)return 4;
                output('S',p,q,count,compose(prefix,block,mod));it->second=true;
            }
        }
        Nat a=(p+h)/q;mpz_class x,y;
        mpz_mul_ui(x.get_mpz_t(),block[0].get_mpz_t(),a);x+=block[1];
        mpz_mul_ui(y.get_mpz_t(),block[2].get_mpz_t(),a);y+=block[3];
        swap(block[1],block[0]);swap(block[0],x);swap(block[3],block[2]);swap(block[2],y);
        p=a*q-p;
        if(p>h)return 5;
        Nat t=D-p*p;if(t%q)return 6;q=t/q;
        ++count;
        if(++used==256){prefix=compose(prefix,block,mod);block=id;used=0;}
        if(count>cap)return 7;
    } while(p!=h || q!=1);
    output('F',h,1,count,compose(prefix,block,mod));
}
