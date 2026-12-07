#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using U = std::uint64_t;
using PP = std::pair<unsigned,unsigned>;

struct Search {
    U bound, min_extra=1, powerful=0, examined=0, viable=0;
    unsigned root=1, cube=1;
    std::vector<unsigned> spf, primes, extras;
    std::vector<PP> fixed;

    explicit Search(U x):bound(x) {
        while (U(root+1)*(root+1)<=x) ++root;
        while (U(cube+1)*(cube+1)*(cube+1)<=x) ++cube;
        spf.resize(std::max(10000U,root)+1);
        for(unsigned p=2;p<spf.size();++p) if(!spf[p]) {
            spf[p]=p;
            if(U(p)*p>=spf.size())continue;
            for(unsigned j=p*p;j<spf.size();j+=p) if(!spf[j]) spf[j]=p;
        }
        for(unsigned n=3;n<=10000;++n) {
            if(n%2==0 || n%5==0)continue;
            auto fs=factor(n);
            U rad=1,cut=100;
            bool ok=true;
            for(auto [p,e]:fs) {rad*=p;cut*=10;if(e==1)ok=false;}
            if(ok && n/rad>cut) {min_extra=n;break;}
        }
        if(min_extra==1) throw std::runtime_error("no initial branching seed found");
        U maxq=bound/min_extra;
        std::vector<bool> composite(maxq+1);
        for(U p=2;p<=maxq;++p) {
            if(composite[p])continue;
            if(p!=2 && p!=5)primes.push_back(p);
            if(p*p<=maxq) for(U j=p*p;j<=maxq;j+=p)composite[j]=true;
        }
    }

    std::vector<PP> factor(unsigned n) const {
        std::vector<PP> fs;
        while(n>1) {
            unsigned p=spf[n],e=0;
            do { n/=p;++e; } while(n%p==0);
            fs.push_back({p,e});
        }
        return fs;
    }

    static U place(U n) {
        U k=10;
        while(n>=k) k*=10;
        return k;
    }

    void check(U f) {
        ++examined;
        std::size_t i=0,j=0;
        U c=0;
        unsigned largest=0;
        while(i<fixed.size() || j<extras.size()) {
            unsigned p,e;
            if(j==extras.size() || (i<fixed.size() && fixed[i].first<extras[j])) {
                p=fixed[i].first;e=fixed[i].second;++i;
            } else {
                p=extras[j];e=1;++j;
            }
            U bp=place(p),be=place(e);
            if(c>f/bp) return;
            c=c*bp+p;
            if(c>f/be) return;
            c=c*be+e;
            largest=p;
        }
        if(10*c>=f-10 || 100*c<f-10 || std::gcd(10*c,f-10)!=1) return;
        ++viable;
        std::cout<<f<<" "<<c<<" "<<largest<<"\n";
    }

    void fill(U f, unsigned start, U threshold, U excess) {
        check(f);
        if(excess<=threshold*10)return;
        for(unsigned i=start;i<primes.size();++i){
            U p=primes[i];
            if(p>bound/f)break;
            if(f%p==0)continue;
            extras.push_back(p);
            fill(f*p,i+1,threshold*10,excess);
            extras.pop_back();
        }
    }

    void run() {
        for(unsigned b=1;b<=cube;b+=2) {
            if (b%5==0)continue;
            auto bf=factor(b);
            if(std::any_of(bf.begin(),bf.end(),[](PP v){return v.second>1;}))continue;
            U b3=U(b)*b*b;
            for(unsigned a=1;U(a)*a<=bound/b3;a+=2) {
                if(a%5==0)continue;
                U u=U(a)*a*b3;
                if(u==1)continue;
                ++powerful;
                fixed=factor(a);
                for(auto &item:fixed)item.second*=2;
                for(auto [p,e]:bf){
                    auto it=std::lower_bound(fixed.begin(),fixed.end(),PP{p,0});
                    if(it==fixed.end() || it->first!=p)fixed.insert(it,{p,3});
                    else it->second+=3;
                }
                U rad=1,threshold=10;
                for(auto [p,e]:fixed){rad*=p;threshold*=10;}
                U excess=u/rad;
                if(excess<=threshold)continue;
                fill(u,0,threshold,excess);
            }
        }
        std::cerr<<"prefix_cap="<<bound<<" powerful_odd_coprime5_seeds="<<powerful
                 <<" first_possible_extra_seed="<<min_extra<<" excess_filtered="<<examined
                 <<" viable_prefixes="<<viable<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U x=std::stoull(argv[1]);if(x<100000 || x>1000000000000ULL)return 2;
    Search(x).run();
}
