// Aggregate the two lexicographically optimal endpoints separately by integer price gap.
#include <array>
#include <cstdlib>
#include <map>
#include <numeric>
#include <utility>
#include "exact_crossing_wide.hpp"

struct Arc { int state, p, n; };
struct Bounds {
    bool live=false;
    int low_p=0,high_p=0,low_n=0,high_n=0,low_s=0,high_s=0,low_f=0,high_f=0;
    void include(const Bounds& next,int p,int n,int f){
        if(!next.live)return;
        Bounds v{true,next.low_p+p,next.high_p+p,next.low_n+n,next.high_n+n,
                 next.low_s+p-n,next.high_s+p-n,next.low_f+f,next.high_f+f};
        if(!live){*this=v;return;}
        low_p=std::min(low_p,v.low_p);high_p=std::max(high_p,v.high_p);
        low_n=std::min(low_n,v.low_n);high_n=std::max(high_n,v.high_n);
        low_s=std::min(low_s,v.low_s);high_s=std::max(high_s,v.high_s);
        low_f=std::min(low_f,v.low_f);high_f=std::max(high_f,v.high_f);
    }
};
#include <iostream>
int main(int argc,char** argv){
    if(argc!=8)return 2;
    int a=std::stoi(argv[1]),d=std::stoi(argv[2]),lo=std::stoi(argv[3]),
        hi=std::stoi(argv[4]),wl=std::stoi(argv[5]),width=std::stoi(argv[6]),audit=std::stoi(argv[7]);
    if(a<1||a>=d||std::gcd(a,d)!=1||lo<2||hi<lo||width<wl||width>=64*CROSSING_LIMBS)return 2;
    const int b=d-a,states=2*(d+1),step=width+2,square=step*step;
    std::vector<std::vector<Arc>> arcs(states);
    for(int gap=-b;gap<=a;++gap){
        bool upper_wins=gap+b<=a;
        int k=std::min(a,gap+b);
        int u=2*(gap+b),v=u+1,ev=2*(k+b),od=2*(gap-k+b);
        arcs[u].push_back({ev,0,0});
        arcs[v].push_back({od+1,0,0});
        auto& winner=arcs[upper_wins?v:u];
        winner.push_back({ev+1,!upper_wins,upper_wins});
        winner.push_back({od,!upper_wins,upper_wins});
    }
    std::vector<std::vector<Bounds>> ext(width+1,std::vector<Bounds>(states));
    for(int s=0;s<states;s+=2)ext[0][s].live=true;
    for(int t=1;t<=width;++t)for(int s=0;s<states;++s)
        for(auto arc:arcs[s])ext[t][s].include(ext[t-1][arc.state],arc.p,arc.n,a*arc.p+b*arc.n);
    auto hit=[&](int p,int n,const Bounds& r){
        if(!r.live)return false;
        const int f=a*p+b*n;
        int mlo=std::max(lo,(f+r.low_f+d-1)/d),mhi=std::min(hi,(f+r.high_f)/d);
        if(mlo>mhi)return false;
        int klo=std::max(1,(p-n+r.low_s+d-1)/d),khi=std::min(hi/a,(p-n+r.high_s)/d);
        for(int k=klo;k<=khi;++k){
            int x=std::max({mlo,p+r.low_p-b*k,n+r.low_n+a*k});
            int y=std::min({mhi,p+r.high_p-b*k,n+r.high_n+a*k});
            if(x<=y)return true;
        }
        return false;
    };
    int init=2*d;
    if(!audit&&!hit(0,0,ext[width][init])&&!hit(1,0,ext[width][init+1]))return 0;
    WideLayer now(static_cast<std::size_t>(states)*square),next(static_cast<std::size_t>(states)*square);
    now.add(init*square,Count(1));now.add((init+1)*square+step,Count(1));
    std::vector<Count> result(hi+1);
    for(int t=1;t<=width;++t){
        next.clear();
        for(std::size_t i=0;i<now.active.size();++i){
            int key=now.active[i],s=key/square,p=key%square/step,n=key%step;
            for(auto arc:arcs[s]){
                int pp=p+arc.p,nn=n+arc.n;
                if(!audit&&!hit(pp,nn,ext[width-t][arc.state]))continue;
                next.add(arc.state*square+pp*step+nn,now.counts[i]);
            }
        }
        std::swap(now,next);
        if(t>=wl||audit){
            std::fill(result.begin(),result.end(),Count(0));
            std::array<Count,2> mass{};
            for(std::size_t i=0;i<now.active.size();++i){
                int key=now.active[i],s=key/square,p=key%square/step,n=key%step,f=a*p+b*n;
                if(audit)mass[s%2]+=now.counts[i];
                if(s%2==0&&p>n&&f>=lo*d&&f<=hi*d&&f%d==0)
                    result[f/d]+=now.counts[i];
            }
            if(audit&&(mass[0]!=(Count(1)<<t)||mass[1]!=(Count(1)<<t)))
                throw std::runtime_error("endpoint population mismatch");
            if(t>=wl)for(int m=lo;m<=hi;++m)if(result[m])
                std::cout<<a<<' '<<d<<' '<<m<<' '<<t<<' '<<decimal(result[m])<<'\n';
        }
        if(now.active.empty())break;
    }
}
