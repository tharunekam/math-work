#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
std::string decimal(W x) {
    std::string s;
    do {s.push_back('0'+x%10); x/=10;} while (x);
    std::reverse(s.begin(),s.end());
    return s;
}
U powmod(U b,unsigned e,U m) {
    U x=1;
    while(e){if(e&1)x=W(x)*b%m;b=W(b)*b%m;e/=2;}
    return x;
}
unsigned digits(unsigned n){unsigned d=1;while(n>=10){++d;n/=10;}return d;}
W powcap(W b,unsigned e,W max) {
    W x=1;
    for(unsigned j=0;j<e;++j){if(x>max/b)return max+1;x*=b;}
    return x;
}
#ifndef FOUR_PRIME_HELPERS_ONLY
int main(int argc,char**argv) {
    unsigned cap=argc>1?std::stoul(argv[1]):2400000;
    if(cap>2400000 || cap<11)return 2;
    std::vector<bool> prime(cap+1,true);
    prime[0]=prime[1]=false;
    for(unsigned i=2;U(i)*i<=cap;++i)if(prime[i])
        for(unsigned j=i*i;j<=cap;j+=i)prime[j]=false;
    std::array<W,32> p10{1};
    for(unsigned j=1;j<p10.size();++j)p10[j]=p10[j-1]*10;
    U primes=0, intervals=0, congruent=0, parsed=0, matches=0;
    for(unsigned q=11;q<=cap;++q){
        if(!prime[q])continue;
        ++primes;
        unsigned l=digits(q);
        U m=U(q)*q, inv10=0;
        for(unsigned k=1;k<10;++k)if((U(k)*m+1)%10==0)inv10=(U(k)*m+1)/10;
        assert(inv10&&10*inv10%m==1);
        U invShift=powmod(inv10,l+1,m),res=W(m-(10*q+2)%m)*invShift%m;
        for(unsigned a=2;a<=24;++a) {
            U pa=1ULL<<a, lead=2*p10[digits(a)]+a;
            W global=p10[l+1]*(lead+1)*10000;
            if(W(pa)*m>global)continue;
            for(unsigned dr=1;dr<=l;++dr){
                U rmin=std::max<W>(3,p10[dr-1]);
                for(unsigned ds=dr;ds<=l;++ds) {
                    U smin=std::max<W>({7,p10[ds-1],rmin+1});
                    if(smin>=q)continue;
                    for(unsigned b=1;b<=15;++b){
                        unsigned db=digits(b);
                        // The ratio 10^digits(c)/s^(c-1) is at most ten.
                        if(powcap(rmin,b-1,global)>global*p10[db]/(10*W(pa)*m))continue;
                        for(unsigned c=1;c<=7;++c){
                            unsigned dc=digits(c),k=dr+db+ds;
                            W hi=(lead+1)*p10[k], lo=lead*p10[k];
                            W upper=hi*p10[dc]*p10[l+1]/(W(pa)*m);
                            W rb=powcap(rmin,b,upper);
                            if(rb>upper || powcap(smin,c,upper/rb)>upper/rb)continue;
                            ++intervals;
                            U t0=W((res+m-c)%m)*powmod(inv10,dc,m)%m;
                            W t=lo+(t0+m-U(lo%m))%m;
                            for(;t<hi;t+=m) {
                                ++congruent;
                                U s=t%p10[ds];
                                if(s<smin||s>=q||!prime[s])continue;
                                W first=t/p10[ds];
                                if(first%p10[db]!=b)continue;
                                U r=(first/p10[db])%p10[dr];
                                if(r<rmin || r>=s || !prime[r] || r==5 || s==5)continue;
                                ++parsed;
                                W C=t*p10[dc]+c, n=C*p10[l+1]+10*q+2;
                                assert(n%m==0);
                                W F=n/m;
                                if(F%pa)continue;
                                W odd=F/pa, rp=powcap(r,b,odd);
                                if(rp>odd || odd%rp || powcap(s,c,odd/rp)!=odd/rp)continue;
                                ++matches;std::cout<<"MATCH "<<a<<" "<<r<<" "<<b<<" "<<s<<" "<<c<<" "<<q<<" "<<decimal(n)<<"\n"<<std::flush;
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout<<"q_cap="<<cap<<" distinct_primes=4 terminal_exponent=2 primes="<<primes<<" feasible_decimal_intervals="<<intervals<<" congruent_prefixes="<<congruent<<" ordered_prime_parses="<<parsed<<" exact_matches="<<matches<<"\n";
}
#endif
