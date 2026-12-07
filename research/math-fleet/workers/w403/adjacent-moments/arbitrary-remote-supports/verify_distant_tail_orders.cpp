// Exact adaptive sieve: unknown high marks are bounded in BOTH real and dyadic moments.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using U=std::uint64_t; using W=unsigned __int128;
constexpr int P=93,F=60,J=9,MAXP=21;
constexpr W Q=W(1)<<P;
constexpr unsigned limit=13333335;
W ceildiv(W a,W b){return (a+b-1)/b;}
struct State {
    std::array<W,MAXP+1> t{};
    std::array<W,J+1> s{};
    std::array<U,12> tm{},sm{};
    U mask=0; int count=0;
};
struct Checks {
    int n,p,phase; bool reverse=false; unsigned m;
    W err,unitS,unitT;
    U calls=0,open=0,totalopen=0,eligible=0,first=0;
    void examine(const State& in,int e){
        calls++;
        // If no exceptional mark beyond F exists, the magnitude forbids m>=2003.
        if(in.count==n)return;
        W unit=W(1)<<(e-1);
        const int r=n-in.count;
        const W full=ceildiv(unitT,unit);
        // At least one of the r unseen marks exceeds (m(m-1)/2-nF-128)/r>P+2.
        assert(U(m-2)*(m-1)/2>U(n)*(F+P+2)+128);
        const W smallTail=full-(full>>(r-1))+1;
        if(in.s[0]>in.t[p]+smallTail+4*F||
           in.t[p]>in.s[0]+ceildiv(unitS,unit)+err)return;
        if(e>F){
            if(open<1000)std::cout<<"open "<<(reverse?-n:n)<<" "<<m<<" "<<phase<<" "<<in.mask<<"\n";
            open++;return;
        }
        // Insertion of either kind has odd leading 2-adic multiplier.
        U parity=(in.tm[1]-in.sm[1])>>e&1;
        for(int bit=0;bit<=1;bit++){
            State st=in;
            if(bit){
                st.count++;st.mask|=U(1)<<e;
                for(int j=p;j>0;j--)st.t[j]+=st.t[j-1]>>e;
                for(int d=1;d<11;d++)st.tm[d]+=(U(d+(reverse?0:2))*st.tm[d+1])<<e;
            }
            if(bit!=parity){
                for(int j=0;j<J;j++)st.s[j]+=st.s[j+1]>>e;
                for(int d=1;d<11;d++)st.sm[d]+=(U(d+(reverse?2:0))*st.sm[d+1])<<e;
            }
            examine(st,e+1);
        }
    }
    void run(int order){
        reverse=(order<0);n=std::abs(order);p=n+(reverse?0:2);assert(p<=MAXP);
        std::array<W,MAXP+1> fact{};fact[0]=1;
        for(int j=1;j<=p;j++)fact[j]=j*fact[j-1];
        W low=Q,high=Q;
        for(m=2;m<=limit;m++){
            W l=low*m,h=high*m;
            int k=31-__builtin_clz(m);
            if(l>=(Q<<(k+1)))k++;
            low=l>>k;high=ceildiv(h,W(1)<<k);
            if(m<2003||m%2==0)continue;
            for(phase=0;phase<P-1;phase++){
                // Target center at empty prefix must overlap the normalized factorial interval.
                if(fact[p]>(W(1)<<(phase+3))||2*fact[p]<(W(1)<<phase))continue;
                W mult=Q>>(phase+1);
                W center=mult*fact[p];
                if(center>high+ceildiv(high,m-1)||center+ceildiv(center,p-1)<low)continue;
                State start;start.tm.fill(1);start.sm.fill(1);start.s[0]=low;
                for(int j=1;j<=J;j++)start.s[j]=start.s[j-1]/(m-j+1);
                for(int j=0;j<=p;j++)start.t[j]=mult*fact[j];
                unitS=ceildiv(8*Q,m);
                unitT=ceildiv(4*center,p);
                err=2*(high-low)+4*F;
                // m(m+1)/2 exceeds nF+log2((n+2)!) throughout this scan.
                assert(U(m-2)*(m-1)/2>U(n)*F+128);
                eligible++;
                examine(start,1);
            }
        }
        std::cout<<"summary "<<(reverse?-n:n)<<" "<<eligible<<" "<<calls<<" "<<open<<"\n"<<std::flush;
    }
};
int main(int argc,char**argv){if(argc<2)return 1;for(int i=1;i<argc;i++){Checks checks;checks.run(std::atoi(argv[i]));}}
