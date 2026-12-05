// Necessary floor test for all repairs with at most six original deletions.
// A new point's individual ceiling violations must be hit by the removed donor points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Bits = std::uint64_t;
using std::vector;
struct ClauseFamily {
    Bits all{};
    int largest{};
    vector<Bits> donor;
    vector<vector<Bits>> covering;
    std::array<Bits,256> cache_key{};
    std::array<bool,256> cache_value{};
    bool two_cover(Bits missing) {
        if (!missing) return true;
        if (std::popcount(missing)>2*largest) return false;
        unsigned slot = static_cast<unsigned>((missing*11400714819323198485ull)>>56);
        if (cache_key[slot]==missing) return cache_value[slot];
        bool yes=false;
        for (Bits first : covering[std::countr_zero(missing)]) {
            Bits rest = missing & ~first;
            if (!rest) {yes=true; break;}
            if (std::popcount(rest)>largest) continue;
            for (Bits next : covering[std::countr_zero(rest)]) {
                if (!(rest & ~next)) {yes=true; break;}
            }
            if (yes) break;
        }
        cache_key[slot]=missing;
        cache_value[slot]=yes;
        return yes;
    }
};

int main(int argc,char** argv) {
    int begin=argc>1?std::stoi(argv[1]):0, end=argc>2?std::stoi(argv[2]):77520;
    int H,K;
    if (!(std::cin>>H>>K) || H<64 || K<1) return 2;
    vector<int> points(K), index(H,-1), rows(H+1),lo(H+1),hi(H+1);
    for(int i=0;i<K;++i) {
        if(!(std::cin>>points[i])||points[i]<0||points[i]>=H||index[points[i]]!=-1)return 2;
        index[points[i]]=i;
    }
    for(int x:points)for(int y:points)if(x+y<=H)++rows[x+y];
    for(int n=64;n<=H;++n){
        int k=std::bit_width(static_cast<unsigned>(n+1))-1,r=0;
        while(r*r<k)++r;
        lo[n]=2*(k-r);hi[n]=2*(k+r);
        if(n<H && (rows[n]<lo[n]||rows[n]>hi[n])) return 2;
    }
    if(rows[H]!=hi[H]+8) return 2;
    vector<std::array<int,2>> pairs;
    for(int x:points)if(x>0 && 2*x<H && index[H-x]>=0)pairs.push_back({index[x],index[H-x]});
    if(2*static_cast<int>(pairs.size())!=rows[H]) return 2;
    vector<ClauseFamily> fam(H);
    for(int x=0;x<H;++x)if(index[x]<0){
        auto &f=fam[x];
        f.donor.resize(K);
        for(int n=64;n<H;++n){
            int y=n-x;
            int gain=2*(y>=0 && index[y]>=0)+(x==y);
            if(rows[n]+gain<=hi[n])continue;
            if(f.covering.size()>=63)return 2;
            Bits b=Bits(1)<<f.covering.size();
            f.covering.emplace_back();
            for(int i=0;i<K;++i){
                int z=n-points[i];
                if(z==x || (z>=0 && index[z]>=0)) f.donor[i]|=b;
            }
        }
        f.all=(Bits(1)<<f.covering.size())-1;
        auto masks=f.donor;
        std::sort(masks.begin(),masks.end(),[](Bits a,Bits b){
            int pa=std::popcount(a),pb=std::popcount(b);
            return pa!=pb?pa>pb:a<b;
        });
        masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
        vector<Bits> maximal;
        for(Bits m:masks)if(m && std::none_of(maximal.begin(),maximal.end(),[m](Bits t){return !(m&~t);})){
            maximal.push_back(m); f.largest=std::max(f.largest,std::popcount(m));
            for(Bits b=m;b;b&=b-1)f.covering[std::countr_zero(b)].push_back(m);
        }
    }
    std::uint64_t pair_tests=0,kept_pairs=0;
    int serial=0, examined=0, maximal_survivors=0;
    std::uint64_t total_options=0;
    for(int i=0;i<int(pairs.size());++i) for(int j=i+1;j<int(pairs.size());++j)
    for(int k=j+1;k<int(pairs.size());++k) for(int l=k+1;l<int(pairs.size());++l)
    for(int mask=0;mask<16;++mask){
        int root=serial++;
        if(root<begin || root>=end)continue;
        ++examined;
        std::array<int,4> ids{pairs[i][mask&1],pairs[j][(mask>>1)&1],pairs[k][(mask>>2)&1],pairs[l][mask>>3]};
        auto residual=rows;
        vector<char> alive(H);
        for(int p:points)alive[p]=1;
        for(int id:ids){
            int x=points[id];
            for(int p:points)if(alive[p] && p+x<=H)residual[p+x]-=p==x?1:2;
            alive[x]=0;
        }
        vector<signed char> state(H,-1);
        auto possible=[&](int x){
            if(index[x]>=0)return bool(alive[x]);
            if(state[x]<0){
                auto &f=fam[x];
                Bits rest=f.all & ~(f.donor[ids[0]]|f.donor[ids[1]]|f.donor[ids[2]]|f.donor[ids[3]]);
                state[x]=f.two_cover(rest);
            }
            return bool(state[x]);
        };
        int best=H;
        for(int n=64;n<H;++n)if(residual[n]<lo[n]){
            int options=0,gain=0;
            for(int x=0;2*x<=n && (options<best || residual[n]+gain<lo[n]);++x){
                int y=n-x;
                if(alive[x] && alive[y])continue;
                if(possible(x) && possible(y)){++options;gain+=x==y?1:2;}
            }
            if(residual[n]+gain<lo[n]){best=0; break;}
            if(options<best){best=options;}
        }
        if(best){
            ++maximal_survivors;total_options+=best;
            // Enumerate only elementary new pairs that can repair an existing floor.
            struct Option {int a,b;};
            struct Floor {int n; vector<Option> opt;};
            vector<Floor> floors;
            for(int n=64;n<H;++n)if(residual[n]<lo[n]){
                Floor f{n,{}};
                for(int x=0;2*x<=n;++x){
                    int y=n-x;
                    if(alive[x]&&alive[y])continue;
                    if(possible(x)&&possible(y))f.opt.push_back({x,y});
                }
                floors.push_back(std::move(f));
            }
            std::sort(floors.begin(),floors.end(),[](const Floor &a,const Floor &b){
                return a.opt.size()<b.opt.size();
            });
            vector<Bits> uncovered(H);
            for(int x=0;x<H;++x)if(index[x]<0){
                auto &f=fam[x];
                uncovered[x]=f.all & ~(f.donor[ids[0]]|f.donor[ids[1]]|f.donor[ids[2]]|f.donor[ids[3]]);
            }
            // Any further deficient row must lose an ordered pair involving p or q.
            // Record sparse lists of all rows within four of their floors.
            vector<vector<int>> endangered(K);
            for(int t=0;t<K;++t)if(alive[points[t]]){
                for(int v:points)if(alive[v]){
                    int n=points[t]+v;
                    if(n>=64 && n<H && residual[n]<=lo[n]+3)endangered[t].push_back(n);
                }
                std::sort(endangered[t].begin(),endangered[t].end(),
                    [&](int a,int b){return residual[a]-lo[a]<residual[b]-lo[b];});
            }
            vector<vector<Option>> row_options(H);
            vector<char> ready(H);
            auto options_for=[&](int n)->const vector<Option>&{
                if(!ready[n]){
                    for(int x=0;2*x<=n;++x){
                        int y=n-x;
                        if(!(alive[x]&&alive[y]) && possible(x) && possible(y))row_options[n].push_back({x,y});
                    }
                    ready[n]=1;
                }
                return row_options[n];
            };
            vector<char> seen(K*K);
            auto allowed=[&](int x,int p,int q){
                if(index[x]>=0) return alive[x] && index[x]!=p && index[x]!=q;
                return !(uncovered[x] & ~(fam[x].donor[p]|fam[x].donor[q]));
            };
            auto check=[&](int p,int q){
                if(p==q || !alive[points[p]] || !alive[points[q]])return;
                if(p>q)std::swap(p,q);
                if(seen[p*K+q])return;
                seen[p*K+q]=1;
                ++pair_tests;
                for(const Floor &f:floors){
                    int n=f.n;
                    int left=residual[n];
                    int a=points[p], b=points[q];
                    if(a<=n && alive[n-a])left-=a==n-a?1:2;
                    if(b<=n && alive[n-b] && n-b!=a)left-=b==n-b?1:2;
                    for(const Option &o:f.opt){
                        if(allowed(o.a,p,q)&&allowed(o.b,p,q)){
                            left+=o.a==o.b?1:2;
                            if(left>=lo[n])break;
                        }
                    }
                    if(left<lo[n])return;
                }
                for(int i : {p,q}){
                    for(int n:endangered[i]){
                        int a=points[p], b=points[q], left=residual[n];
                        if(a<=n && alive[n-a])left-=a==n-a?1:2;
                        if(b<=n && alive[n-b] && n-b!=a)left-=b==n-b?1:2;
                        if(left>=lo[n])continue;
                        for(const Option &o:options_for(n))if(allowed(o.a,p,q)&&allowed(o.b,p,q)){
                            left+=o.a==o.b?1:2;
                            if(left>=lo[n])break;
                        }
                        if(left<lo[n])return;
                    }
                }
                std::array<int,6> deleted{points[ids[0]],points[ids[1]],points[ids[2]],points[ids[3]],points[p],points[q]};
                std::sort(deleted.begin(),deleted.end());++kept_pairs;
                for(int x:deleted)std::cout<<x<<' ';
                std::cout<<'\n';
            };
            auto emit=[&](const Option &o){
                int x=o.a,y=o.b;
                Bits rx=uncovered[x],ry=uncovered[y];
                // At least one removed donor must hit the first uncovered clause.
                int side=rx?x:y;
                Bits req=rx?rx:ry;
                for(int p=0;p<K;++p){
                    if(!alive[points[p]])continue;
                    if(req && !(fam[side].donor[p] & (req & -req)))continue;
                    for(int q=0;q<K;++q)if(q!=p && alive[points[q]] && allowed(x,p,q) && allowed(y,p,q))check(p,q);
                }
            };
            if(floors.empty()){
                for(int p=0;p<K;++p)for(int q=p+1;q<K;++q)check(p,q);
            }else{
                for(const Option &o:floors.front().opt)emit(o);
            }
        }
    }
    std::cerr<<"cores "<<examined<<" eligible maximal survivors "<<maximal_survivors
             <<" options on rarest floor "<<total_options<<" candidate pairs "<<pair_tests<<" surviving six presentations "<<kept_pairs<<'\n';
}
