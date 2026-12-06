// Bound phase-specific order-3125 fibres using exact 128-bit residues.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Wide = unsigned __int128;
using Buckets = std::vector<std::uint32_t>;
constexpr std::uint32_t count = 1u << 21, mask = count - 1;
constexpr unsigned Q = 3125;
Wide decimal(const std::string& s) {
    Wide v=0;
    for(char c:s) {
        if(c<'0'||c>'9'||v>((~Wide(0))-(c-'0'))/10) throw "decimal overflow";
        v=v*10+(c-'0');
    }
    return v;
}
Wide addmod(Wide a, Wide b, Wide p) { return a>=p-b ? a-(p-b) : a+b; }
Wide squaremod(Wide a, Wide p) {
    Wide z=0, b=a;
    while(b) { if(b&1) z=addmod(z,a,p); b>>=1; a=addmod(a,a,p); }
    return z;
}
struct Types { std::vector<Buckets> vals; std::vector<unsigned> ids; };
Types build(const std::vector<Wide>& fib, unsigned D, Wide p, bool square) {
    Types out;
    for(unsigned h=0;h<6;h++) {
        Buckets r;
        for(unsigned k=0;k<Q;k++) {
            Wide x=fib[(2*h+12*k)%D];
            if(square) x=squaremod(x,p);
            r.push_back(std::uint32_t(x)&mask);
        }
        std::sort(r.begin(),r.end());
        auto it=std::find(out.vals.begin(),out.vals.end(),r);
        unsigned id=unsigned(it-out.vals.begin());
        if(it==out.vals.end()) out.vals.push_back(std::move(r));
        out.ids.push_back(id);
    }
    return out;
}
void ids(const std::vector<unsigned>& xs) { for(auto x:xs) std::cout<<' '<<x; }
int main() {
    unsigned D; std::string s;
    while(std::cin>>D>>s) {
        Wide p=decimal(s);
        if(D!=6250 && D!=12500 && D!=18750 && D!=37500) return 1;
        std::vector<Wide> fib(D+2);
        fib[1]=1;
        for(unsigned k=2;k<=D+1;k++) fib[k]=addmod(fib[k-1],fib[k-2],p);
        auto returns=[&](unsigned k){return fib[k]==0 && fib[k+1]==1;};
        if(!returns(D)) return 2;
        for(unsigned q:{2u,3u,5u}) if(D%q==0 && returns(D/q)) return 3;
        Types a=build(fib,D,p,false), b=build(fib,D,p,true);
        std::cout<<D<<' '<<s<<" X";ids(a.ids);std::cout<<" Y";ids(b.ids);std::cout<<" P";
        for(auto& x:a.vals) for(auto& y:b.vals) {
            Buckets hist(count,0);
            for(auto u:x) for(auto v:y) hist[(u+v)&mask]++;
            std::uint32_t best=0, delta=std::uint32_t(p)&mask;
            for(std::uint32_t i=0;i<count;i++) best=std::max(best,hist[i]+hist[(i+delta)&mask]);
            std::cout<<' '<<best;
        }
        std::cout<<std::endl;
    }
}
