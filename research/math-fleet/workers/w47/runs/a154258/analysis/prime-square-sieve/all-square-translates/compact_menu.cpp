#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using U = std::uint64_t;
constexpr unsigned B=8;
using Bits=std::array<U,B>;
unsigned pop(U a){return __builtin_popcountll(a);}
void need(bool q){if(!q) throw std::runtime_error("invalid menu");}

#include "prime_test.hpp"

int main(int argc,char** argv) {
    if(argc!=5 && argc!=6)return 2;
    const bool coordinate=argc==6 && std::string(argv[5])=="--coordinate";
    if(argc==6 && !coordinate)return 2;
    unsigned lo=std::stoul(argv[1]),hi=std::stoul(argv[2]);need(lo>=1732051 && hi<=2000000 && lo<=hi);
    std::ifstream stored(argv[3],std::ios::binary);std::ofstream out(argv[4]);
    need(stored.good() && out.good());
    std::vector<U> f{0,1};
    while(f.back()<U(2000001)*2000001)f.push_back(f.back()+f[f.size()-2]);
    std::map<U,std::pair<unsigned,unsigned>> sums;
    for(unsigned i=2; f[i]<U(2000001)*2000001; ++i)
        for(unsigned j=2;f[j]<2000001;++j)
            if(f[i]%2||f[j]%2) sums.try_emplace(f[i]+f[j]*f[j],i,j);
    std::vector<U> base;
    for(const auto &[s,ij]:sums) if(s<=4000000)base.push_back(s);
    need(base.size()<=64*B);
    std::map<U,Bits> coverage;
    std::vector<bool> comp(hi+1);
    for(unsigned q=2;U(q)*q<=hi;++q) if(!comp[q])
        for(unsigned b=q*q;b<=hi;b+=q)comp[b]=true;
    auto mask=[&](U d) {
        auto [it,fresh]=coverage.try_emplace(d,Bits{});
        if(fresh) for(unsigned k=0;k<base.size();++k)
            if(sums.count(base[k]+d))it->second[k/64]|=U(1)<<(k%64);
        return &it->second;
    };
    std::vector<std::pair<U,const Bits*>> movers;
    if(coordinate) {
        std::set<U> displacements;
        // Changing only one Fibonacci coordinate simultaneously covers entire rows or columns.
        for(unsigned u=2;f[u]<4000000;++u) {
            for(unsigned v=u+1;f[v]<U(hi)*hi;++v) {
                if(f[u]%2==f[v]%2)displacements.insert(f[v]-f[u]);
            }
        }
        for(unsigned u=2;f[u]*f[u]<4000000;++u) {
            for(unsigned v=u+1;f[v]<=hi;++v) {
                if(f[u]%2==f[v]%2)displacements.insert(f[v]*f[v]-f[u]*f[u]);
            }
        }
        for(auto d:displacements) {
            if(d==0)continue;
            auto cover=mask(d);
            unsigned count=0;for(auto z:*cover)count+=pop(z);
            if(count>=5)movers.emplace_back(d,cover);
        }
    }
    unsigned roots=0,maxMenu=0,maxRoot=0;U oldTotal=0,total=0,points=0;
    std::map<unsigned,unsigned> hist;
    for(unsigned m=lo;m<=hi;++m) if(!comp[m]) {
        ++roots;
        unsigned size=std::upper_bound(base.begin(),base.end(),2*m)-base.begin();
        std::map<U,const Bits*> candidates;
        Bits remaining{};
        for(unsigned k=0;k<size;++k) {
            int i=stored.get(),j=stored.get();need(i>=2 && j>=2 && unsigned(i)<f.size() && unsigned(j)<f.size());
            U d=f[i]+f[j]*f[j]-base[k];
            need(d>0 && !(d%2));
            if(!candidates.count(d)) candidates.emplace(d,mask(d));
            remaining[k/64]|=U(1)<<(k%64);
        }
        oldTotal+=candidates.size(); points+=size;
        for(const auto &[d,cover]:movers)
            if(!candidates.count(d) && d+3<=U(m)*m && prime(U(m)*m-d))candidates.emplace(d,cover);
        std::vector<U> chosen;
        unsigned left=size;
        while(left) {
            unsigned best=0;U distance=0;
            for(const auto &[d,covered]:candidates) {
                unsigned score=0;
                for(unsigned w=0;w<B;++w)score+=pop(remaining[w]&(*covered)[w]);
                if(score>best) {best=score;distance=d;}
            }
            need(best>0);
            chosen.push_back(distance);left-=best;
            auto hit=candidates.at(distance);
            for(unsigned w=0;w<B;++w)remaining[w]&=~(*hit)[w];
            candidates.erase(distance);
        }
        // Remove any redundant greedy selections, in reverse order.
        std::vector<unsigned> uses(size,0);
        for(auto d:chosen)for(unsigned k=0;k<size;++k)uses[k]+=((*mask(d))[k/64]>>(k%64))&1;
        for(unsigned q=chosen.size();q>0;--q) {
            auto d=chosen[q-1];auto v=mask(d);bool needed=false;
            for(unsigned k=0;k<size;++k)if(uses[k]==1 && (((*v)[k/64]>>(k%64))&1)){needed=true;break;}
            if(needed)continue;
            chosen.erase(chosen.begin()+q-1);
            for(unsigned k=0;k<size;++k)uses[k]-=((*v)[k/64]>>(k%64))&1;
        }
        std::sort(chosen.begin(),chosen.end());
        total+=chosen.size();++hist[chosen.size()];
        if(chosen.size()>maxMenu){maxMenu=chosen.size();maxRoot=m;}
        out<<m;
        for(auto d:chosen)out<<' '<<d;
        out<<'\n';
    }
    need(stored.get()==EOF && stored.eof());out.close();need(out.good());
    std::cout<<"roots "<<roots<<" targets "<<points<<" original_prime_count_by_root "<<oldTotal
             <<" compressed_prime_count_by_root "<<total<<" largest_menu "<<maxMenu<<" first_largest_root "<<maxRoot<<'\n';
    for(auto [k,v]:hist)std::cout<<k<<' '<<v<<'\n';
}
