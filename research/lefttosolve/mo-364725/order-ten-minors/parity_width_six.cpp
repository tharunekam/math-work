// Search parity repairs on at most nine vertices for a width-six deficit.
// Build with -DCOLS=16 or -DCOLS=17.
#ifndef COLS
#define COLS 17
#endif
static_assert(COLS==16 || COLS==17);
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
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
    void inspect(int blocked) {
        ++tests;
        std::array<std::vector<std::pair<int,int>>,COLS> G;
        std::vector<std::vector<std::pair<int,int>>> specials;
        std::array<unsigned,COLS> piv{};int rk=0;
        for(int r=0;r<84;r++)if(deg[r]>=2&&r!=blocked){
            std::vector<std::pair<int,int>> terms;unsigned z=0;
            for(int j=0;j<COLS;j++)if((bd[H[j]]>>r)&1){terms.emplace_back(j,incidence(tri[r],top[H[j]]));z|=1u<<j;}
            while(z){int p=std::countr_zero(z);if(!piv[p]){piv[p]=z;rk++;break;}z^=piv[p];}
            if(terms.size()==2){auto[a,x]=terms[0];auto[b,y]=terms[1];G[a].emplace_back(b,-x*y);G[b].emplace_back(a,-x*y);}
            else specials.push_back(terms);
        }
        if(rk<COLS){binary_prune++;return;}
        std::array<int,COLS> ori{};ori[0]=1;std::vector<int> q{0};bool balanced=true;
        for(unsigned i=0;i<q.size();i++)for(auto[v,s]:G[q[i]]){
            if(!ori[v]){ori[v]=ori[q[i]]*s;q.push_back(v);}else if(ori[v]!=ori[q[i]]*s)balanced=false;
        }
        if(q.size()!=COLS)std::abort();
        for(auto& row:specials){
            int sum=0;for(auto[v,s]:row)sum+=ori[v]*s;
            if(std::abs(sum)==1){++units;return;}
        }
        auto path=[&](auto&& self,int v,int end,int product,unsigned seen,int target)->bool{
            if(v==end)return product==target;
            for(auto[w,s]:G[v])if(!(seen>>w&1)&&self(self,w,end,product*s,seen|(1u<<w),target))return true;
            return false;
        };
        if(!balanced)for(auto& row:specials)if(row.size()==3){
            for(auto[a,x]:row)for(auto[b,y]:row)if(a<b&&path(path,a,b,1,1u<<a,-x*y)){++units;return;}
        }
        bool five=false;for(auto& row:specials)if(row.size()==5)five=true;
        if(!balanced&&five)for(unsigned mask=0;mask<(1u<<COLS);mask+=2){
            bool eligible=false;for(auto& row:specials)if(row.size()==5){
                int z=0;for(auto[v,s]:row)z+=(mask>>v&1)?s:-s;if(std::abs(z)==1)eligible=true;
            }
            if(!eligible)continue;
            unsigned seen=1;std::vector<int> visit{0};
            for(unsigned i=0;i<visit.size();i++)for(auto[w,s]:G[visit[i]])if(!(seen>>w&1)&&
                ((((mask>>w)^(mask>>visit[i]))&1)==unsigned(s<0))){seen|=1u<<w;visit.push_back(w);}
            if(visit.size()==COLS){++units;return;}
        }
        if(balanced){
            int g=0;for(auto& row:specials){int z=0;for(auto[v,s]:row)z+=ori[v]*s;g=std::__gcd(g,std::abs(z));}
            if(g!=1){++torsion;return;}
        }
        ++open;if(open<=15){std::cout<<"open "<<blocked;for(int t:H)std::cout<<' '<<top[t];std::cout<<'\n';}
    }
    void finish(int extra){
        ++families;inspect(-1);
        if(count(odd)==4&&!extra)for(int r=0;r<84;r++)if(deg[r]>=2)inspect(r);
    }
    int cost(int t,int extra)const{
        for(int r:ids[t]){
            int threshold=(odd>>r&1)?3:2;
            if(deg[r]>=threshold+2)return -1;
            if(deg[r]==threshold)extra++;
        }
        return extra<=extra_cap?extra:-1;
    }
    void dfs(Bits pending,Bits unavailable,int used,int extra){
        if(stopped)return;
        if(++nodes>limit){stopped=true;return;}
        int left=COLS-H.size();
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
        for(auto[t,e]:best){
            unavailable|=Bits(1)<<t;
            H.push_back(t);for(int r:ids[t])deg[r]++;
            dfs(pending^bd[t],unavailable,std::max(used,32-std::countl_zero(top[t])),e);
            H.pop_back();for(int r:ids[t])deg[r]--;
        }
    }
    void run(int type,std::uint64_t maxnodes){
        limit=maxnodes;int i=0,j=0;
        for(unsigned m=0;m<512;m++){if(std::popcount(m)==3)tri[i++]=m;if(std::popcount(m)==4)top[j++]=m;}
        for(int t=0;t<126;t++){int k=0;for(int r=0;r<84;r++)if((tri[r]&top[t])==tri[r]){
            ids[t][k++]=r;bd[t]|=Bits(1)<<r;covers[r].push_back(t);
        }}
        odd=bd[0];if(type==6){auto t=std::find(top.begin(),top.end(),23u)-top.begin();odd^=bd[t];}
        extra_cap=(6-type)/2;initial_vertices=type==4?4:5;
        dfs(odd,0,initial_vertices,0);
        std::cout<<"type "<<type<<" nodes "<<nodes<<" cutoff "<<stopped<<" H "<<families<<" charts "<<tests
                 <<" binary_deficient "<<binary_prune<<" tree_units "<<units<<" nonprimitive "<<torsion<<" open "<<open<<'\n';
    }
};
int main(int argc,char**argv){if(argc!=3)return 2;Search s;s.run(std::atoi(argv[1]),std::stoull(argv[2]));}
