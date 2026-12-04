// Direct Boolean enumeration. For quotient primitivity, reject supports lying in a
// projective line over some prime divisor of a nonzero two-minor.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using M=std::uint64_t;
using N=std::uint32_t;
struct Row {M needs;M vector;};
unsigned weight(M x) {return __builtin_popcountll(x);}
bool full_rank(const std::vector<Row>& records, M present, unsigned goal) {
    if (!goal) return true;
    std::array<M,64> basis{};
    unsigned rank=0;
    for (auto rec:records) {
        if (rec.needs & ~present) continue;
        M v=rec.vector;
        while (v) {
            auto k=__builtin_ctzll(v);
            if (basis[k]) v^=basis[k];
            else {basis[k]=v;if (++rank==goal) return true;break;}
        }
    }
    return false;
}
int main() {
    unsigned n,d,nu,nl,nr,ns;
    if (!(std::cin>>n>>d>>nu>>nl>>nr>>ns) || n>63) return 1;
    std::vector<M> units(nu),improper(nl);
    for(auto& u:units) std::cin>>u;
    for(auto& l:improper) std::cin>>l;
    std::vector<Row> relations(nr);
    for(auto& z:relations) std::cin>>z.needs>>z.vector;
    for(unsigned tag=0;tag<ns;++tag) {
        M fixed,domain;
        std::cin>>fixed>>domain;
        std::vector<unsigned> indices;
        for(unsigned i=0;i<n;++i) if (((domain ^ fixed)>>i)&1) indices.push_back(i);
        unsigned k=indices.size();
        if(k>24 || (fixed&~domain)) return 2;
        N end=1U<<k;
        std::vector<std::uint8_t> forbidden(end);
        std::vector<Row> keep;
        for(M f:units) {
            if(f&~domain) continue;
            N key=0;
            for(unsigned j=0;j<k;++j) if ((f>>indices[j])&1) key|=1U<<j;
            forbidden[key]=1;
        }
        // Upward closure by coordinate-wise maximum on the Boolean cube.
        for(N stride=1;stride<end;stride<<=1)
            for(N j=0;j<end;j+=stride*2)
                for(N s=j;s<j+stride;++s) forbidden[s+stride]|=forbidden[s];
        for(auto r:relations) if(r.vector && !(r.needs&~domain)) keep.push_back(r);
        std::array<std::array<M,4096>,2> expansion{};
        for(unsigned part=0;part<2;++part) {
            for(N z=1;z<4096;++z) {
                unsigned bit=__builtin_ctz(z)+12*part;
                expansion[part][z]=expansion[part][z&(z-1)] | (bit<k ? M(1)<<indices[bit] : 0);
            }
        }
        std::uint64_t nounit=0,linear=0;
        std::vector<M> good;
        for(N subset=0;subset<end;++subset) {
            if (forbidden[subset]) continue;
            ++nounit;
            M mask=fixed|expansion[0][subset&4095]|expansion[1][subset>>12];
            if (std::any_of(improper.begin(),improper.end(),[mask](M line){return !(mask&~line);})) continue;
            ++linear;
            if(weight(mask)>=d && full_rank(keep,mask,weight(mask)-d)) good.push_back(mask);
        }
        std::cout<<nounit<<' '<<linear<<' '<<good.size();
        for(auto m:good) std::cout<<' '<<m;
        std::cout<<'\n';
    }
}
