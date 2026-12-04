// Search the first positive column (A,B,C) and nearby sections aP+bQ.
// All masks are necessary conditions. Infinity and zero differences are retained.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Mask = std::uint64_t;

struct Point { int x = -1, y = 0; };
struct Residues {
    int prime;
    std::vector<int> inverse, cube;
    std::vector<Mask> masks;
    const std::vector<std::pair<int,int>>& indices;
    int radius;
    int mod(int x) const { x %= prime; return x < 0 ? x + prime : x; }
    Point add(Point A, Point B) const {
        if (A.x == -1) return B;
        if (B.x == -1) return A;
        int slope;
        if (A.x == B.x) {
            if (mod(A.y+B.y)==0) return {};
            slope = mod(mod(3*A.x*A.x)*inverse[mod(2*A.y)]);
        } else {
            slope = mod((B.y-A.y)*inverse[mod(B.x-A.x)]);
        }
        int x = mod(slope*slope-A.x-B.x);
        return {x, mod(slope*(A.x-x)-A.y)};
    }
    std::vector<Point> multiples(Point P) const {
        std::vector<Point> values(2*radius+1);
        for(int i=1;i<=radius;++i) {
            auto V = add(values[radius+i-1],P);
            values[radius+i] = V;
            values[radius-i] = {V.x,mod(-V.y)};
        }
        return values;
    }
    Residues(int p, const std::vector<std::pair<int,int>>& ij, int r)
        : prime(p), inverse(p), cube(p), masks(p*p, (Mask(1)<<ij.size())-1),
          indices(ij), radius(r) {
        inverse[1]=1;
        for(int x=2;x<p;++x) inverse[x]=mod(-(p/x)*inverse[p%x]);
        std::vector<int> cubed(p);
        for(int i=0;i<p;++i){cubed[i]=mod(mod(i*i)*i);cube[cubed[i]]=1;}
        for(int x=0;x<p;++x) for(int y=0;y<p;++y) {
            const int denominator=mod(cubed[x]-cubed[y]);
            if(!denominator) continue;
            const int v=mod((1-cubed[y])*inverse[denominator]);
            const int D=mod(v*(1-v));
            if(!D) continue;
            const int b=mod(v*cubed[x]);
            const Point P{mod(-4*D),mod(4*D*(2*v-1))};
            const Point Q{mod(mod(-4*D*x)*y),mod(4*D*(2*b-1))};
            const int d=mod(Q.y-P.y);
            if(!d) continue;
            auto pp=multiples(P), qq=multiples(Q);
            Mask good=0;
            for (unsigned i=0;i<ij.size();++i) {
                auto [n,m]=ij[i];
                Point S=add(pp[r+n],qq[r+m]);
                // Reduction at infinity is discarded only when the unit part
                // of y(S)-y(P), a cube there, rules out the required ratio.
                if(S.x<0 ? cube[inverse[d]] : cube[mod((S.y-P.y)*inverse[d])])
                    good |= Mask(1)<<i;
            }
            masks[p*x+y]=good;
        }
    }
    Mask get(int A,int B,int C) const {
        int i=inverse[A%prime];
        if(!i) return (Mask(1)<<indices.size())-1;
        return masks[prime*mod(i*B)+mod(i*C)];
    }
};

int main(int argc, char** argv) {
    if(argc!=4) return 2;
    int H=std::atoi(argv[1]), radius=std::atoi(argv[2]), nprimes=std::atoi(argv[3]);
    if(radius<2||radius>9||nprimes<1||nprimes>60||H<3) return 2;
    std::vector<std::pair<int,int>> ij;
    for(int n=-radius;n<=radius;++n) for(int m=-radius;m<=radius;++m) {
        if(std::abs(n)+std::abs(m)>radius || (n+m-1)%3!=0) continue;
        if((n==1&&m==0)||(n==0&&m==1))continue;
        ij.emplace_back(n,m);
    }
    assert(ij.size()<64);
    std::vector<Residues> tests;
    for(int p=7;int(tests.size())<nprimes;p+=6) {
        bool prime=true;for(int d=5;d*d<=p;++d) if(p%d==0) prime=false;
        if(prime) tests.emplace_back(p,ij,radius);
    }
    std::cerr<<"indices "<<ij.size()<<"; primes";
    for(auto& test:tests)std::cerr<<" "<<test.prime;
    std::cerr<<"\n";
    std::uint64_t count=0, pairs=0, survivors=0;
    for(int C=3;C<=H;++C) for(int B=2;B<C;++B) {
        int g=std::gcd(B,C);
        for(int A=1;A<B;++A) {
            if(std::gcd(A,g)!=1)continue;
            ++count;
            Mask good=(Mask(1)<<ij.size())-1;
            for(auto& t:tests) {
                good &= t.get(A,B,C);
                if(!good) break;
            }
            if(!good) continue;
            if(std::popcount(good)>=2) ++pairs;
            while(good) {
                int i=std::countr_zero(good);
                std::cout<<A<<" "<<B<<" "<<C<<" "<<ij[i].first<<" "<<ij[i].second<<"\n";
                good &= good-1;
                ++survivors;
            }
        }
    }
    std::cerr<<"primitive triples "<<count<<"; local sections "<<survivors
             <<"; triples with at least two local sections "<<pairs<<"\n";
}
