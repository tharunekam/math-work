// Sieve signed combinations on the triple elliptic quotient at good primes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

#include "mw_finite.hpp"

std::vector<Mix> makeMixes(int pointCount) {
    std::vector<Mix> result;
    for(int u=5;u<=pointCount;++u) {
        result.push_back({u,0,0,2});
        result.push_back({u,u,0,1});
        result.push_back({u,u,u,1});
        for(int v=5;v<u;++v)for(int sign:{-1,1})result.push_back({u,sign*v,0,1});
    }
    const int stop=std::min(pointCount,12);
    for(int u=5;u<=stop;++u)for(int v=5;v<u;++v)for(int w=5;w<v;++w)
        for(int s:{-1,1})for(int z:{-1,1})result.push_back({u,s*v,z*w,0});
    return result;
}

int main() {
    int id,d,n;
    RationalLabel h,left,right;
    while(std::cin>>id>>d>>h.numerator>>h.rootDen>>left.numerator>>left.rootDen
             >>right.numerator>>right.rootDen>>n) {
        std::vector<RootPoint> roots(n);
        for(auto& t:roots) if(!(std::cin>>t.n>>t.q>>t.j>>t.k)) return 2;
        auto mix=makeMixes(n);
        std::vector<Candidate> candidates;
        U64 raw=0;
        std::vector<std::pair<int,int>> counts;
        for(int p=401;counts.size()<24;++p) {
            if(!prime(p)) continue;
            Curve curve(p);
            const int a=d%p,b=curve.label(h);
            if(a==0 || b==0 || a==b) continue;
            curve.set(a,b);
            std::vector<bool> sq(p),allowed(p);
            for(int x=0;x<p;++x) sq[x*x%p]=true;
            int le=curve.label(left),ri=curve.label(right);
            for(int x=0;x<p;++x) allowed[x]=sq[x]&&sq[(x+a)%p]&&sq[(x+b)%p]&&sq[(x+le)%p]&&sq[(x+ri)%p];
            std::vector<Point> pts;
            for(auto pt:roots) pts.push_back(curve.reduce(pt,h.rootDen));
            std::array<std::vector<Point>,3> bases;
            for(int k=0;k<=2;++k) bases[k]=curve.base(pts,k);
            std::vector<Point> mixed;
            for(auto m:mix) mixed.push_back(curve.add(curve.add(curve.signedTerm(pts,m.a),
                curve.signedTerm(pts,m.b)),curve.signedTerm(pts,m.c)));
            auto pass=[&](int group,int code) {
                auto sum=curve.add(mixed[group],bases[mix[group].bound][code]);
                return sum.x<0 || allowed[sum.x];
            };
            if(counts.empty()) {
                for(int i=0;i<int(mix.size());++i) {
                    const int limit=bases[mix[i].bound].size();
                    raw+=limit;
                    for(int code=0;code<limit;++code)if(pass(i,code))candidates.push_back({i,code});
                }
            } else {
                candidates.erase(std::remove_if(candidates.begin(),candidates.end(),
                    [&](Candidate v){return !pass(v.mix,v.code);}),candidates.end());
            }
            counts.push_back({p,static_cast<int>(candidates.size())});
        }
        for(auto v:candidates) {
            const auto m=mix[v.mix];
            std::cout<<"candidate "<<id<<' '<<m.a<<' '<<m.b<<' '<<m.c<<' '<<m.bound<<' '<<v.code<<'\n';
        }
        std::cout<<"chart "<<id<<' '<<raw;
        for(auto [p,z]:counts)std::cout<<' '<<p<<' '<<z;
        std::cout<<'\n';
    }
}
