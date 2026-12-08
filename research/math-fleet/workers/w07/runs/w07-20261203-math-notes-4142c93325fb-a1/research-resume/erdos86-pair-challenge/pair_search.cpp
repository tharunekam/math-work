// Exact two-direction best response on Q4--Q6, with seeded candidate generation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <utility>
#include <vector>
using Mask = uint32_t;
using Bits = uint64_t;
using Graph = std::array<Bits,7>; // Each index is a lower endpoint with the direction bit deleted.
using Score = std::pair<int,int>; // edge count, minus D
struct Choice { Mask mask; int degree_cost; };
struct Block { std::vector<Choice> by_size[33]; int largest = 0; };
int n, N;
std::mt19937_64 random_bits;
int bitcount(Bits bits) { return std::popcount(bits); }
int edge_index(int v,int d) { return (v & ((1<<d)-1)) | ((v>>(d+1))<<d); }
Bits edge_bit(int v,int d) { return Bits(1)<<edge_index(v,d); }
bool has(const Graph& g,int v,int d) { return g[d] & edge_bit(v,d); }
bool valid(const Graph& g) {
    for (int i=0;i<n;++i) for(int j=0;j<i;++j) for(int v=0;v<N;++v)
        if (!(v & ((1<<i)|(1<<j))) && has(g,v,i) && has(g,v^(1<<j),i) && has(g,v,j) && has(g,v^(1<<i),j)) return false;
    return true;
}
Score score(const Graph& g) {
    int edges=0, corners=0;
    for(int v=0;v<N;++v) {
        int d=0; for(int k=0;k<n;++k) d += has(g,v,k);
        edges+=d; corners+=d*(d-1)/2;
    }
    edges/=2; return {edges, -(corners - (n-1)*edges + n*(n-1)*N/8)};
}
struct PairSearch {
    int i,j,m;
    std::array<std::vector<int>,4> vertices;
    Block blocks[4];
    int old_count;
    long long nodes=0;
    static constexpr long long limit=3000000;
    Graph fixed;
    PairSearch(const Graph& g,int a,int b) : i(a),j(b),m(N/4), fixed(g) {
        old_count=bitcount(g[i])+bitcount(g[j]); fixed[i]=fixed[j]=0;
        std::vector<int> base;
        for (int v=0;v<N;++v) if (!(v & ((1<<i)|(1<<j)))) base.push_back(v);
        std::array<std::vector<Mask>,4> neighborhoods; std::array<std::vector<int>,4> costs;
        for(int t=0;t<4;++t) {
            int d=t<2?i:j, other=t<2?j:i;
            for(int v:base) vertices[t].push_back(v | ((t%2)<<other));
            auto &vs=vertices[t]; auto &s=blocks[t];
            std::vector<Mask> neighborhood(m); std::vector<int> cost(m);
            for(int x=0;x<m;++x) for(int k=0;k<n;++k) if (k!=d && k!=other) {
                const int v=vs[x]; const bool h1=has(fixed,v,k), h2=has(fixed,v^(1<<d),k);
                cost[x]+=int(h1)+int(h2);
                if(h1 && h2) {
                    int y=int(std::lower_bound(vs.begin(),vs.end(),v^(1<<k))-vs.begin());
                    neighborhood[x]|=Mask(1)<<y;
                }
            }
            neighborhoods[t]=neighborhood; costs[t]=cost;
            std::array<int,16> left{}, right{}; int nl=0,nr=0;
            for(int x=0;x<m;++x) if(bitcount(vs[x])%2==0) left[nl++]=x; else right[nr++]=x;
            Mask rights=0; for(int b=0;b<nr;++b) rights|=Mask(1)<<right[b];
            auto maxleft=[&](auto&& self,int x,Mask allowed,int size)->void {
                if(x==nl) {s.largest=std::max(s.largest,size+bitcount(allowed));return;}
                self(self,x+1,allowed,size); self(self,x+1,allowed&~neighborhood[left[x]],size+1);
            };
            maxleft(maxleft,0,rights,0);
        }
        int slack=-old_count; for(auto&s:blocks) slack+=s.largest;
        for(int t=0;t<4;++t) {
            auto &s=blocks[t]; const auto &cost=costs[t];const auto &nhood=neighborhoods[t];
            const int cutoff=s.largest-slack;
            const auto &vs=vertices[t];std::array<int,16> left{};int nl=0;Mask rights=0;
            for(int x=0;x<m;++x) if(bitcount(vs[x])%2==0)left[nl++]=x;else rights|=Mask(1)<<x;
            auto rightsets=[&](auto&& self,Mask chosen,Mask remaining,int size,int penalty)->void {
                s.by_size[size].push_back({chosen,penalty});
                if(size<=cutoff)return;
                while(remaining){int x=std::countr_zero(remaining);Mask bit=Mask(1)<<x;remaining^=bit;self(self,chosen^bit,remaining,size-1,penalty-cost[x]);}
            };
            auto leftsets=[&](auto&& self,int a,Mask chosen,Mask allowed,int size,int penalty)->void {
                if(size+bitcount(allowed)+nl-a<cutoff)return;
                if(a==nl){int total=penalty;for(Mask rem=allowed;rem;rem&=rem-1)total+=cost[std::countr_zero(rem)];rightsets(rightsets,chosen|allowed,allowed,size+bitcount(allowed),total);return;}
                self(self,a+1,chosen,allowed,size,penalty);int x=left[a];
                self(self,a+1,chosen|(Mask(1)<<x),allowed&~nhood[x],size+1,penalty+cost[x]);
            };
            leftsets(leftsets,0,0,rights,0,0);
        }
    }
    bool best(const Graph& current,Graph& result,bool random_ties) {
        int upper=0;for(auto &s:blocks) upper+=s.largest;
        for(int count=upper;count>=old_count;--count) {
            int min_cost=std::numeric_limits<int>::max(); long long ties=0; Mask best_masks[4]={};
            const int loss=upper-count;
            for(int a=0;a<=std::min(loss,blocks[0].largest);++a) for(int b=0;b<=std::min(loss-a,blocks[1].largest);++b)
            for(int c=0;c<=std::min(loss-a-b,blocks[2].largest);++c) {
                const int e=loss-a-b-c; if (e>blocks[3].largest) continue;
                for(auto A:blocks[0].by_size[blocks[0].largest-a]) for(auto B:blocks[1].by_size[blocks[1].largest-b])
                for(auto C:blocks[2].by_size[blocks[2].largest-c]) for(auto D:blocks[3].by_size[blocks[3].largest-e]) {
                    if(++nodes>limit) return false;
                    if(A.mask & B.mask & C.mask & D.mask) continue;
                    const int cost=A.degree_cost+B.degree_cost+C.degree_cost+D.degree_cost+
                        bitcount(A.mask&C.mask)+bitcount(A.mask&D.mask)+bitcount(B.mask&C.mask)+bitcount(B.mask&D.mask);
                    if(cost>min_cost) continue;
                    if(cost<min_cost) ties=0;
                    ++ties;
                    if(cost==min_cost && (!random_ties || random_bits()%ties)) continue;
                    min_cost=cost;best_masks[0]=A.mask;best_masks[1]=B.mask;best_masks[2]=C.mask;best_masks[3]=D.mask;
                }
            }
            if(ties) {
                result=fixed;
                for(int t=0;t<4;++t) for(int x=0;x<m;++x) if((best_masks[t]>>x)&1) result[t<2?i:j] |= edge_bit(vertices[t][x],t<2?i:j);
                if(!valid(result) || score(result)<score(current)) std::abort();
                return true;
            }
        }
        std::abort();
    }
};
Graph q6seed() {
    constexpr uint32_t masks[]={0x7ebeb16b,0x27d7e73d,0xeb6b7bd6,0xd764edfb,0xda9627ce,0xf93cfb9b};
    Graph g{};for(int d=0;d<6;++d)g[d]=masks[d];return g;
}
struct Flow {
    int value[66][66]={};
    void add(int u,int v,int capacity){value[u][v]+=capacity;}
    std::array<bool,66> cut(){
        for(;;){ std::array<int,66> parent; parent.fill(-1); int queue[66];int p=0,q=1;queue[0]=64;parent[64]=64;
            while(p<q && parent[65]<0){int u=queue[p++];for(int v=0;v<66;++v)if(value[u][v]>0&&parent[v]<0){parent[v]=u;queue[q++]=v;} }
            if(parent[65]<0){std::array<bool,66> reach{};for(int v=0;v<66;++v)reach[v]=parent[v]>=0;return reach;}
            int path=10000000;for(int k=65;k!=64;k=parent[k])path=std::min(path,value[parent[k]][k]);
            for(int k=65;k!=64;k=parent[k]){value[parent[k]][k]-=path;value[k][parent[k]]+=path;}
        }
    }
};
Graph glued() {
    Graph h=q6seed(),g{};std::array<int,6> perm={0,1,2,3,4,5};int change=random_bits()%6;
    if(change>=3)std::shuffle(perm.begin(),perm.end(),random_bits);else if(change==2)std::swap(perm[random_bits()%6],perm[random_bits()%6]);
    int translate=random_bits()%64;
    for(int d=0;d<6;++d)for(int v=0;v<64;++v)if(!(v&(1<<d))&&has(h,v,d)){
        int other=translate;for(int k=0;k<6;++k)if(v&(1<<k))other^=1<<perm[k];
        g[d]|=edge_bit(v,d);g[perm[d]]|=edge_bit(other|64,perm[d]);
    }
    // Weighted independent set on the intersection. Optimize cardinality, then degree cost, then a random tie-break.
    Flow flow;
    for(int v=0;v<64;++v){
        int degree_sum=0;for(int d=0;d<6;++d)degree_sum+=int(has(g,v,d))+int(has(g,v|64,d));
        int w=100000-degree_sum*128+int(random_bits()%2); // 100000 > 64*12*128
        if(bitcount(v)%2)flow.add(v,65,w);else{flow.add(64,v,w);for(int d=0;d<6;++d)if(has(g,v,d)&&has(g,v|64,d))flow.add(v,v^(1<<d),10000000);}
    }
    auto reach=flow.cut();for(int v=0;v<64;++v)if(reach[v]!=(bitcount(v)%2==1))g[6]|=edge_bit(v,6);
    return g;
}
Graph seed(int mode) {
    Graph g{};
    if(n==7)return glued();
    if(mode==0 && n==6) return q6seed();
    if(mode==1 && n==6) {
        g=q6seed(); const int iter=2+random_bits()%6;
        for(int u=0;u<iter;++u){ int x=random_bits()%N;Graph h=g;for(int d=0;d<n;++d)h[d]^=edge_bit(x,d);if(valid(h))g=h; } return g;
    }
    if(mode==2) { // Every square has odd parity before the optional perturbation.
        Bits gauge=random_bits();
        for(int d=0;d<n;++d) for(int v=0;v<N;++v) if(!(v&(1<<d))) {
            int h=bitcount(v&((1<<d)-1))%2 ^ ((gauge>>v)&1) ^ ((gauge>>(v^(1<<d)))&1);
            if(h)g[d]|=edge_bit(v,d);
        }
    }
    if(mode==3 || mode==2){
        std::vector<std::pair<int,int>> edges;for(int d=0;d<n;++d)for(int v=0;v<N;++v)if(!(v&(1<<d)))edges.emplace_back(d,v);
        std::shuffle(edges.begin(),edges.end(),random_bits);for(auto [d,v]:edges)if(!has(g,v,d)){g[d]|=edge_bit(v,d);if(!valid(g))g[d]^=edge_bit(v,d);}
    }
    return g;
}
void print_graph(const Graph& g) {
    for(int d=0;d<n;++d) { std::cout<<std::hex<<g[d]<<' '; }
    std::cout<<std::dec;
}
int main(int argc,char** argv){
    n=argc>1?std::atoi(argv[1]):6;if(n<4||n>7)return 2;N=1<<n;
    const int rounds=argc>2?std::atoi(argv[2]):20,mode=argc>3?std::atoi(argv[3]):1;
    random_bits.seed(argc>4?std::atoi(argv[4]):86);
    if (mode==8 && n==4) {
        int feasible=0,higher=0,maxdef=-100;std::array<int,100> hist{};
        for(int a=0;a<256;++a)for(int b=0;b<256;++b){
            Graph g{};g[0]=a;g[1]=b;if(!valid(g))continue;++feasible;
            PairSearch p(g,2,3);Graph h{};if(!p.best(g,h,false))std::abort();auto [e,nd]=score(h);
            if(nd<0)++higher;
            maxdef=std::max(maxdef,-nd);++hist[50-nd];
        }
        std::cout<<"feasible projections "<<feasible<<" positive "<<higher<<" worst D "<<maxdef<<std::endl;
        for(int k=-50;k<50;++k)if(hist[k+50])std::cout<<k<<' '<<hist[k+50]<<std::endl;
        return 0;
    }
    std::vector<std::pair<int,int>> pairs;for(int i=0;i<n;++i)for(int j=0;j<i;++j)pairs.emplace_back(i,j);
    for(int r=0;r<rounds;++r){ Graph g=seed(mode);if(!valid(g))std::abort();if(n==7){auto ss=score(g);std::cout<<"seed "<<r<<" E "<<ss.first<<" D "<<-ss.second<<std::endl;}bool settled=false;int caps=0,moves=0;
        for(int pass=0;pass<30;++pass){ std::shuffle(pairs.begin(),pairs.end(),random_bits); bool improved=false;int skipped=0;
            for(auto [i,j]:pairs){ PairSearch p(g,i,j);Graph h{};if(!p.best(g,h,true)){++skipped;++caps;continue;}if(score(h)>score(g)){g=h;improved=true;++moves;} }
            if(!improved){settled=!skipped;break;}
        }
        auto [edges,negdef]=score(g);std::cout<<r<<" E "<<edges<<" D "<<-negdef<<" complete "<<settled<<" caps "<<caps<<" moves "<<moves;
        if(settled && negdef<0){std::cout<<" masks ";print_graph(g);}std::cout<<std::endl;
        if(settled && negdef<0)return 0;
    }
    return 0;
}
