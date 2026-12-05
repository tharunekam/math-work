#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <gmpxx.h>
using Z=mpz_class;
using U=unsigned long;
Z gcdz(const Z&a,const Z&b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}

int main(int argc,char**argv){
    if(argc!=5)return 2;U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]),I=std::stoul(argv[3]),H=std::stoul(argv[4]);
    if(lo<3||hi<lo||hi>65536||I>511||H>4000000)return 2;
    std::vector<U> ps={7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101};
    std::vector<std::vector<bool>> squares;for(U p:ps){std::vector<bool>s(p);for(U i=0;i<p;++i)s[i*i%p]=true;squares.push_back(s);}
    std::vector<U> hist(10);U models=0,ints=0,rational=0,exact=0;
    for(U n=lo;n<=hi;++n){
        Z N=Z(n)*(n*n-4);std::vector<Z>T(I+1),P(I+1);T[0]=2;T[1]=n;
        for(U i=2;i<=I;++i){T[i]=n*T[i-1]-T[i-2];if(i%2){P[i]=(T[i]-n)/N;if(P[i]*N!=T[i]-n)std::abort();}}
        for(U i=3;i<=I;i+=2)for(U j=i+2;j<=I;j+=2)for(U k=j+2;k<=I;k+=2){
            ++models;Z g=gcdz(gcdz(P[i],P[j]),P[k]),a=P[i]/g,b=P[j]/g,c=P[k]/g;
            auto F=[&](const Z&x)->Z{return (1+a*x)*(1+b*x)*(1+c*x);};
            std::set<Z> marks={g*n*(n-2),g*n*(n+2)};
            for(auto&x:marks){Z y=F(x);if(!mpz_perfect_square_p(y.get_mpz_t()))std::abort();}
            Z d=c-a-b,den=a*b;
            if(d>0&&d%den==0)marks.insert(d/den);
            for(U t=0;t<=I;++t){
                Z v=n+T[t],q=g*N;
                if(q%v==0){Z x=q/v;++rational;if(marks.find(x)==marks.end()){Z y=F(x);if(mpz_perfect_square_p(y.get_mpz_t()))marks.insert(x);}}
            }
            std::vector<U> live(H);for(U h=0;h<H;++h)live[h]=h+1;
            for(U z=0;z<ps.size()&&live.size()>4;++z){
                U p=ps[z],A=mpz_fdiv_ui(a.get_mpz_t(),p),B=mpz_fdiv_ui(b.get_mpz_t(),p),C=mpz_fdiv_ui(c.get_mpz_t(),p);
                std::vector<bool> ok(p);for(U h=0;h<p;++h)ok[h]=squares[z][(1+A*h)*(1+B*h)*(1+C*h)%p];
                live.erase(std::remove_if(live.begin(),live.end(),[&](U h){return !ok[h%p];}),live.end());
            }
            for(U x:live)if(!marks.count(Z(x))){Z y=F(Z(x));++exact;if(mpz_perfect_square_p(y.get_mpz_t()))marks.insert(Z(x));}
            ++hist[std::min<std::size_t>(9,marks.size())];
            if(marks.size()>=4){
                std::cout<<n<<" "<<i<<" "<<j<<" "<<k<<" "<<a<<" "<<b<<" "<<c<<" |";
                for(auto& x:marks)std::cout<<" "<<x;std::cout<<"\n";
            }
        }
    }
    std::cerr<<"models "<<models<<" initial square roots "<<exact<<" integral projective marks tested "<<rational<<" histogram";
    for(U h=0;h<hist.size();++h)if(hist[h])std::cerr<<" "<<h<<":"<<hist[h];std::cerr<<"\n";
}
