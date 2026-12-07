// Independent checks on the finite-field root finder in the actual production binary source.
#define main bandEntryPoint
#include "../search/band.cpp"
#undef main

static u64 ordinaryPower(u64 a,u64 e,u64 p){
    u64 x=1;while(e){if(e&1)x=static_cast<u128>(x)*a%p;a=static_cast<u128>(a)*a%p;e>>=1;}return x;
}
static bool trialPrime(u64 p){for(u64 d=2;d<=p/d;d++)if(p%d==0)return false;return p>=2;}
int main(){
    unsigned small=0,large=0;
    for(u64 p=2;p<=5000;p++)if(trialPrime(p)){
        Roots want;
        for(u64 z=0;z<p;z++)if(modulo(oddCubic(z)-210768,p)==0)want.push_back(z);
        Roots got=primeRoots(p,210768);std::sort(got.begin(),got.end());
        if(got!=want)throw std::runtime_error("exhaustive small-prime discrepancy");
        small++;
    }
    for(u64 p: {1000000007ULL,2147483647ULL,4294967291ULL,9999999967ULL,999999999989ULL}){
        if(!trialPrime(p))throw std::runtime_error("nonprime test modulus");
        for(u64 i=0;i<120;i++){
            const u64 z=static_cast<u128>(i*i+17)*(p/7)%p;
            const u64 target=modulo(oddCubic(z),p),disc=modulo(4-3*static_cast<i128>(z)*z,p);
            // Since z is one known root, the other factor is X^2+zX+z^2-1.
            // Euler's criterion determines its exact number of distinct roots.
            const unsigned quad=disc==0?1:(ordinaryPower(disc,(p-1)/2,p)==1?2:0);
            const unsigned expected=1+quad-(modulo(3*static_cast<i128>(z)*z-1,p)==0);
            Roots got=primeRoots(p,target);std::sort(got.begin(),got.end());
            if(got.size()!=expected||!std::binary_search(got.begin(),got.end(),z)||
               std::adjacent_find(got.begin(),got.end())!=got.end())throw std::runtime_error("large-prime discrepancy");
            for(u64 t:got)if(modulo(oddCubic(t)-target,p))throw std::runtime_error("invalid reported root");
            large++;
        }
    }
    std::cout<<"all small prime moduli through 5000: "<<small<<"; constructed large-prime cubics: "<<large<<"\n";
}
