#pragma once
#include <array>
#include <cstdint>
#include <cstdlib>
#include <vector>

using U64=std::uint64_t;
struct RationalLabel { std::int64_t numerator; int rootDen; };
struct RootPoint { U64 n,q,j,k; };
struct Point { int x,y; };
struct Mix { int a,b,c,bound; };
struct Candidate { int mix,code; };
const Point infinity{-1,0};

inline bool prime(int n) {
    for (int j=2;j<=n/j;++j) if (n%j==0) return false;
    return n>=2;
}

class Curve {
    int p, quadratic, linear;
    std::vector<int> inverse;
public:
    Curve(int modulus): p(modulus),inverse(p) {
        inverse[1]=1;
        for(int a=2;a<p;++a) inverse[a]=p-(p/a)*inverse[p%a]%p;
    }
    int mod(std::int64_t x) const { int y=int(x%p);return y<0 ? y+p : y; }
    int label(RationalLabel r) const {
        const auto f=inverse[r.rootDen%p];
        return mod(mod(r.numerator)*f%p*f);
    }
    void set(int d,int third) { quadratic=mod(d+third);linear=mod(d*third); }
    Point reduce(RootPoint x,int thirdDen) const {
        const int q=x.q%p;
        if (!q) return infinity;
        int i=inverse[q],a=x.n%p*i%p,b=x.j%p*i%p,c=x.k%p*i%p*inverse[thirdDen%p]%p;
        return {a*a%p,a*b%p*c%p};
    }
    Point neg(Point a) const { return a.x<0 ? a : Point{a.x,mod(-a.y)}; }
    Point add(Point a,Point b) const {
        if(a.x<0) return b;
        if(b.x<0) return a;
        int num,den;
        if(a.x==b.x) {
            if(a.y!=b.y || a.y==0) return infinity;
            num=mod(3*a.x*a.x+2*quadratic*a.x+linear);den=mod(2*a.y);
        } else {num=mod(b.y-a.y);den=mod(b.x-a.x);}
        const int slope=num*inverse[den]%p,xx=mod(slope*slope-quadratic-a.x-b.x);
        return {xx,mod(slope*(a.x-xx)-a.y)};
    }
    std::vector<Point> base(const std::vector<Point>& pts,int bound) const {
        std::vector<Point> list{infinity};
        for(int j=0;j<4;++j) {
            std::vector<Point> multiples(2*bound+1,infinity),next;
            for(int k=1;k<=bound;++k) {
                multiples[bound+k]=add(multiples[bound+k-1],pts[j]);
                multiples[bound-k]=neg(multiples[bound+k]);
            }
            next.reserve(list.size()*multiples.size());
            for(auto old:list)for(auto m:multiples)next.push_back(add(old,m));
            list.swap(next);
        }
        return list;
    }
    Point signedTerm(const std::vector<Point>& pts,int i) const {
        return i==0 ? infinity : i<0 ? neg(pts[-i-1]) : pts[i-1];
    }
};

