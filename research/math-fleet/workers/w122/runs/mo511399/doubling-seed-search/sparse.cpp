#include <array>
#include <cstdint>
#include <iostream>
#include <gmpxx.h>

using U=std::uint64_t;
using W=__uint128_t;
template<int P> struct Mod {
    std::array<bool,P> ok{};
    void init(U x,U d) {
        std::array<bool,P> squares{};
        for (int i=0;i<P;++i) squares[i*i%P]=true;
        for (int v=0;v<P;++v) {
            const U r=(4*v+3)%P;
            ok[v]=squares[(d%P)*((x+1)%P)%P*(1+x%P*r*r)%P];
        }
    }
    bool passes(U v) const {return ok[v%P];}
};
template<int... P> struct Mods;
template<> struct Mods<> {void init(U,U){} bool passes(U)const{return true;}};
template<int P,int... Q> struct Mods<P,Q...> : Mods<Q...> {
    Mod<P> first;
    void init(U x,U d){first.init(x,d);Mods<Q...>::init(x,d);}
    bool passes(U v)const{return first.passes(v)&&Mods<Q...>::passes(v);}
};
int main(){
    U x,d,start,limit,px=0,pd=0,total=0,known=0,tests=0,hits=0,streams=0;
    Mods<64,63,65,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73> sieve;
    while(std::cin>>x>>d>>start>>limit){
        if(x!=px||d!=pd){sieve.init(x,d);px=x;pd=d;}
        ++streams;
        U M=4*x;
        U v=U((W(d)*start*start-1)/M)-1;
        U step=d*(2*start+M), delta=2*d*M;
        for(U t=start;t<=limit;t+=M,v+=step,step+=delta){
            ++total;
            if(!sieve.passes(v)) continue;
            if(v==x||4*v+1==x){++known;continue;}
            ++tests;
            mpz_class r=4*v+3;
            mpz_class n=mpz_class(d)*(x+1)*(1+x*r*r);
            if(mpz_perfect_square_p(n.get_mpz_t())){
                mpz_class y;
                mpz_sqrt(y.get_mpz_t(),n.get_mpz_t());y*=t;
                std::cout<<v<<' '<<x<<' '<<y<<'\n';++hits;
            }
        }
    }
    std::cerr<<"streams="<<streams<<" candidates="<<total<<" universal="<<known
             <<" exact="<<tests<<" additional="<<hits<<'\n';
}
