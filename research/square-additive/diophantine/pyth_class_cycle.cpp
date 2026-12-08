// Exact reciprocal-orbit C4s for selected squareclasses, with no quadratic cost across unrelated classes.
#include "pyth_product_graph.hpp"
#include <limits>
int main(int argc,char**argv){
    if(argc<3)return 2;const int H=std::stoi(argv[1]);if(H<2||H>15000)return 3;
    std::vector<unsigned> sp(2*H+1);for(int p=2;p<=2*H;++p)if(!sp[p])for(int j=p;j<=2*H;j+=p)if(!sp[j])sp[j]=p;
    std::vector<u64> log(2*H+1),sf(2*H+1,1);
    for(int x=2;x<=2*H;++x){int p=sp[x];log[x]=log[x/p]+mix(2*p);sf[x]=sf[x/p]%p?sf[x/p]*p:sf[x/p]/p;}
    std::vector<Direction> ds;std::vector<unsigned> next;std::unordered_map<u64,unsigned> first;
    unsigned reserve=unsigned(0.21L*H*H+H);ds.reserve(reserve);next.reserve(reserve);first.reserve(reserve);
    constexpr unsigned unused=std::numeric_limits<unsigned>::max();
    for(int m=2;m<=H;++m)for(int n=1+(m%2);n<m;n+=2)if(std::gcd(m,n)==1){
        u64 a=u64(m-n)*(m+n),b=2ULL*m*n;
        u64 D=sf[m-n]*sf[m+n]*sf[m]*sf[n];D=D%2?2*D:D/2;
        u64 LH=log[m-n]+log[m+n]-log[2]-log[m]-log[n];
        if(a<b){std::swap(a,b);LH=-LH;}
        unsigned id=ds.size();auto entry=first.emplace(D,id);next.push_back(entry.second?unused:entry.first->second);
        entry.first->second=id;ds.push_back({a,b,LH,D});
    }
    for(int ix=2;ix<argc;++ix){
        const u64 K=std::stoull(argv[ix]);if(!K)return 4;
        std::vector<End> ends;
        for(const auto& item:first){
            u64 D=item.first,g=std::gcd(D,K),left=D/g,right=K/g;
            if(left>std::numeric_limits<u64>::max()/right)continue;
            u64 E=left*right;if(E<D)continue;
            auto at=first.find(E);if(at==first.end())continue;
            for(unsigned i=item.second;i!=unused;i=next[i])
                for(unsigned j=D==E?next[i]:at->second;j!=unused;j=next[j]){
                    u64 code=(u64(i)<<33)|(u64(j)<<1);
                    ends.push_back({canonical(ds[i].loghash+ds[j].loghash),code});
                    ends.push_back({canonical(ds[i].loghash-ds[j].loghash),code|1});
                }
        }
        Stats stats;stats.edges=ends.size()/2;
        // Unit fixed-point orbits are intentionally excluded from this full-witness test.
        if(analyse(ends,ds,stats))return 0;
        std::cout<<"class "<<H<<" "<<K<<" "<<ds.size()<<" "<<stats.edges<<" "<<stats.pruned_nodes
                 <<" "<<stats.kept_edges<<" "<<stats.hash_collisions<<std::endl;
    }
}
