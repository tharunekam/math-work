// A width-eight escape has binary odd triangle support of size four, six or eight.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <numeric>
#include <vector>
using Bits=unsigned __int128;
int first(Bits x){auto low=std::uint64_t(x);return low?std::countr_zero(low):64+std::countr_zero(std::uint64_t(x>>64));}
int count(Bits x){return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));}
int incidence(unsigned r,unsigned t){return std::popcount(r&((t^r)-1))%2?-1:1;}
struct Search{
    std::array<unsigned,84> tri{};std::array<unsigned,126> top{};
    std::array<Bits,126> bd{};std::array<std::array<int,4>,126> ids{};
    std::array<std::vector<int>,84> covers;std::array<int,84> deg{};
    std::vector<int> H;Bits odd=0;int extra_cap=0,initial_vertices=0;
    std::uint64_t limit,nodes=0,families=0,tests=0,binary_prune=0,units=0,torsion=0,open=0;
    bool stopped=false;
    std::vector<std::array<int,126>> automorphisms;

    using Row=std::array<int,18>;
    static bool unit(std::vector<Row> M) {
        long long a[18][18];for(int i=0;i<18;i++)for(int j=0;j<18;j++)a[i][j]=M[i][j];
        long long den=1;
        for(int j=0;j<17;j++){
            int p=j;while(p<18&&!a[p][j])++p;if(p==18)return false;
            if(p!=j)for(int k=j;k<18;k++)std::swap(a[j][k],a[p][k]);
            auto pivot=a[j][j];
            for(int i=j+1;i<18;i++)for(int k=j+1;k<18;k++)a[i][k]=(a[i][k]*pivot-a[i][j]*a[j][k])/den;
            den=pivot;
        }
        return std::abs(a[17][17])==1;
    }
    std::vector<Row> row;
    std::vector<unsigned> bits;
    std::vector<int> available;
    bool binary(std::vector<int> const& order,int b1,int b2,std::vector<Row>& B) {
        std::array<unsigned,18> piv{};B.clear();
        for(int r:order)if(r!=b1&&r!=b2){
            unsigned x=bits[r];
            while(x){int p=std::countr_zero(x);if(!piv[p]){piv[p]=x;B.push_back(row[r]);break;}x^=piv[p];}
            if(B.size()==18)return true;
        }
        return false;
    }
    void inspect(int b1,int b2) {
        ++tests;std::vector<int> order=available;std::vector<Row> B;
        if(!binary(order,b1,b2,B)){++binary_prune;return;}
        if(unit(B)){++units;return;}
        std::mt19937 gen(469589);
        for(int it=0;it<48;it++){
            std::shuffle(order.begin(),order.end(),gen);
            if(!binary(order,b1,b2,B))std::abort();
            if(unit(B)){++units;return;}
        }
        if(++open<=28){
            std::cout<<"open "<<b1<<" "<<b2;for(int t:H)std::cout<<' '<<top[t];std::cout<<'\n';
        }
    }
    void finish(int extra){
        ++families;row.assign(84,{});bits.assign(84,0);available.clear();
        for(int r=0;r<84;r++)if(deg[r]>=2){
            available.push_back(r);
            for(int j=0;j<18;j++)if((bd[H[j]]>>r)&1){row[r][j]=incidence(tri[r],top[H[j]]);bits[r]|=1u<<j;}
        }
        int allowed=(8-count(odd))/2-extra;
        auto n=available.size();
        std::vector<Row> B;
        if(!binary(available,-1,-1,B)){
            std::uint64_t z=1+(allowed>0?n:0)+(allowed>1?n*(n-1)/2:0);
            tests+=z;binary_prune+=z;return;
        }
        inspect(-1,-1);
        if(allowed>0)for(int r:available)inspect(r,-1);
        if(allowed>1)for(int r:available)for(int s:available)if(r<s)inspect(r,s);
    }
    int cost(int t,int extra)const{
        for(int r:ids[t]){
            int threshold=(odd>>r&1)?3:2;
            if(deg[r]>=threshold && ((deg[r]-threshold)%2==0))extra++;
        }
        return extra<=extra_cap?extra:-1;
    }
    void dfs(Bits pending,Bits unavailable,int used,int extra){
        if(stopped)return;
        if(++nodes>limit){stopped=true;return;}
        int left=18-H.size();
        if(!pending){if(!left)finish(extra);return;}
        if(count(pending)>4*left)return;
        int next_limit=1<<std::min(9,used+1);
        std::vector<std::pair<int,int>> best;
        for(Bits m=pending;m;m&=m-1){
            int r=first(m);std::vector<std::pair<int,int>> options;
            for(int t:covers[r])if(top[t]<unsigned(next_limit)&&!(unavailable>>t&1)){
                int e=cost(t,extra);if(e>=0)options.emplace_back(t,e);
            }
            if(options.empty())return;
            if(best.empty()||options.size()<best.size())best=std::move(options);
        }
        Bits done=0;
        Bits incoming=unavailable;
        std::vector<const std::array<int,126>*> stab;
        if(H.size()<3){
            Bits avail_options=0;for(auto [t,e]:best){(void)e;avail_options|=Bits(1)<<t;}
            for(auto const& perm:automorphisms){
                bool ok=true;
                for(int u:H)if(std::find(H.begin(),H.end(),perm[u])==H.end()){ok=false;break;}
                if(!ok)continue;
                for(Bits z=incoming;z;z&=z-1)if(!(incoming>>perm[first(z)]&1)){ok=false;break;}
                if(!ok)continue;
                for(auto [t,e]:best){(void)e;if(!(avail_options>>perm[t]&1)){ok=false;break;}}
                if(ok)stab.push_back(&perm);
            }
        }
        for(auto[t,e]:best){
            if(done>>t&1)continue;
            Bits orbit=Bits(1)<<t;
            for(auto p:stab)orbit|=Bits(1)<<(*p)[t];
            done|=orbit;
            unavailable|=Bits(1)<<t;
            H.push_back(t);for(int r:ids[t])deg[r]++;
            dfs(pending^bd[t],unavailable,std::max(used,32-std::countl_zero(top[t])),e);
            H.pop_back();for(int r:ids[t])deg[r]--;
            unavailable|=orbit;
        }
    }
    void run(int type,std::uint64_t maxnodes){
        limit=maxnodes;int i=0,j=0;
        for(unsigned m=0;m<512;m++){if(std::popcount(m)==3)tri[i++]=m;if(std::popcount(m)==4)top[j++]=m;}
        for(int t=0;t<126;t++){int k=0;for(int r=0;r<84;r++)if((tri[r]&top[t])==tri[r]){
            ids[t][k++]=r;bd[t]|=Bits(1)<<r;covers[r].push_back(t);
        }}
        auto tet=[&](unsigned mask){return bd[std::find(top.begin(),top.end(),mask)-top.begin()];};
        odd=tet(15u);initial_vertices=4;
        if(type==6){odd^=tet(23u);initial_vertices=5;}
        if(type==80){odd^=tet(240u);initial_vertices=8;}
        if(type==81){odd^=tet(113u);initial_vertices=7;}
        if(type==82){odd^=tet(51u);initial_vertices=6;}
        if(type==83){odd^=tet(23u)^tet(43u);initial_vertices=6;}
        if(type==84){odd=0;for(int r=0;r<84;r++)if(std::popcount(tri[r]&3u)==1&&std::popcount(tri[r]&12u)==1&&std::popcount(tri[r]&48u)==1)odd|=Bits(1)<<r;initial_vertices=6;}
        if(type!=4&&type!=6&&(type<80||type>84))std::abort();
        if(count(odd)!=(type<10?type:8))std::abort();
        extra_cap=(8-count(odd))/2;
        std::array<int,9> p;std::iota(p.begin(),p.end(),0);std::array<int,512> ti{};for(int j=0;j<126;j++)ti[top[j]]=j;
        do {
            auto relabel=[&](unsigned s){unsigned z=0;for(int i=0;i<9;i++)if(s>>i&1)z|=1u<<p[i];return z;};
            bool good=true;
            for(Bits z=odd;z;z&=z-1){int r=first(z);unsigned rr=relabel(tri[r]);auto j=std::lower_bound(tri.begin(),tri.end(),rr)-tri.begin();if(!(odd>>j&1)){good=false;break;}}
            if(good){std::array<int,126> perm{};for(int j=0;j<126;j++)perm[j]=ti[relabel(top[j])];automorphisms.push_back(perm);}
        }while(std::next_permutation(p.begin(),p.begin()+initial_vertices));
        dfs(odd,0,initial_vertices,0);
        std::cout<<"type "<<type<<" symmetries "<<automorphisms.size()<<" nodes "<<nodes<<" cutoff "<<stopped<<" H "<<families<<" charts "<<tests
                 <<" binary_deficient "<<binary_prune<<" physical_units "<<units<<" nonprimitive "<<torsion<<" open "<<open<<'\n';
    }
};
int main(int argc,char**argv){if(argc!=3)return 2;Search s;s.run(std::atoi(argv[1]),std::stoull(argv[2]));}
