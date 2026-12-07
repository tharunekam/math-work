// All automorphic two-layer gluings of the Q6 witness, retaining optimal vertical independent sets.
#define main pair_search_program
#include "pair_search.cpp"
#undef main
#include <map>
#include <string>
using WideBits=unsigned __int128;
struct Link {int to,back,cap;};
struct Dinic {
    std::vector<Link> edges[66]; int level[66],cursor[66];
    void arc(int a,int b,int cap){int x=edges[a].size(),y=edges[b].size();edges[a].push_back({b,y,cap});edges[b].push_back({a,x,0});}
    bool levels(){std::fill(level,level+66,-1);int q[66],a=0,b=0;q[b++]=64;level[64]=0;
        while(a<b){int u=q[a++];for(auto e:edges[u])if(e.cap>0&&level[e.to]<0){level[e.to]=level[u]+1;q[b++]=e.to;}}return level[65]>=0;}
    int push(int x,int flow){if(x==65)return flow;for(int &j=cursor[x];j<int(edges[x].size());++j){auto &e=edges[x][j];if(e.cap>0&&level[e.to]==level[x]+1){int moved=push(e.to,std::min(flow,e.cap));if(moved){e.cap-=moved;edges[e.to][e.back].cap+=moved;return moved;}}}return 0;}
    void solve(){while(levels()){std::fill(cursor,cursor+66,0);while(push(64,10000000)){} }}
    void reachable(WideBits out[66],WideBits in[66]){
        for(int x=0;x<66;++x){out[x]=WideBits(1)<<x;for(auto e:edges[x])if(e.cap>0)out[x]|=WideBits(1)<<e.to;}
        for(int k=0;k<66;++k)for(int x=0;x<66;++x)if((out[x]>>k)&1)out[x]|=out[k];
        for(int x=0;x<66;++x){in[x]=0;for(int k=0;k<66;++k)if((out[k]>>x)&1)in[x]|=WideBits(1)<<k;}
    }
};
static const std::pair<int,int> swaps[2][6]={
    {{0,12},{1,5},{1,45},{0,4},{0,44},{1,13}},
    {{2,1},{2,41},{4,13},{2,9},{4,5},{4,45}}};
int main(int argc,char**argv){
    n=7;N=128;const int begin=argc>1?std::atoi(argv[1]):0,end=argc>2?std::atoi(argv[2]):720;
    int permutation_count=0,transforms=0,positive_transforms=0,raw_positive=0,basic_rejected=0,capsets=0;
    bool only_seeds=argc>3&&std::string(argv[3])=="seeds";
    std::map<int,int> defect_hist;std::map<std::pair<int,int>,int> survival_hist;
    Graph base=q6seed();std::array<int,6> perm={0,1,2,3,4,5};
    Bits odds=0;for(int v=0;v<64;++v)if(bitcount(v)%2)odds|=Bits(1)<<v;
    do{int pi=permutation_count++;if(pi<begin||pi>=end)continue;
        for(int tr=0;tr<64;++tr){++transforms;int P[64];for(int v=0;v<64;++v){P[v]=tr;for(int d=0;d<6;++d)if((v>>d)&1)P[v]^=1<<perm[d];}
            Graph g=base;for(int d=0;d<6;++d){for(int v=0;v<64;++v)if(!((v>>d)&1)&&has(base,v,d))g[perm[d]]|=edge_bit(P[v]|64,perm[d]);}
            Dinic network;for(int v=0;v<64;++v){int deg=0;for(int d=0;d<6;++d)deg+=int(has(g,v,d))+int(has(g,v|64,d));
                int weight=1000-deg;
                if((odds>>v)&1)network.arc(v,65,weight);else{network.arc(64,v,weight);for(int d=0;d<6;++d)if(has(g,v,d)&&has(g,v|64,d))network.arc(v,v^(1<<d),10000000);}
            }
            network.solve();WideBits out[66],in[66];network.reachable(out,in);
            auto vertical=[&](WideBits sside){return (Bits(sside)^odds);};
            g[6]=vertical(out[64]);const auto initial=score(g);const auto [e,negD]=initial;++defect_hist[-negD];
            if(negD>=0)continue;
            ++positive_transforms;
            int local=0;bool capped=false;
            auto visit=[&](auto&& self,WideBits yes,WideBits no)->void{
                if(capped)return;
                Bits unknown=~Bits(yes|no);
                if(unknown){int x=std::countr_zero(unknown);self(self,yes|out[x],no);self(self,yes,no|in[x]);return;}
                if(local>=10000){capped=true;++capsets;return;}++local;++raw_positive;g[6]=vertical(yes);
                if(score(g)!=initial||!valid(g))std::abort();
                for(int slice=0;slice<2;++slice)for(auto &repair:swaps){Graph h=g;for(auto [d,v]:repair){int df=slice?perm[d]:d;int z=slice?(P[v]|64):v;h[df]^=edge_bit(z,df);}if(valid(h)&&score(h)>initial){++basic_rejected;return;}}
                ++survival_hist[{e,-negD}];std::cout<<"candidate "<<pi<<' '<<tr<<' '<<e<<' '<<-negD<<' ';print_graph(g);std::cout<<'\n';
                if(only_seeds)return;
                bool complete=true;for(int i=0;i<7;++i)for(int j=0;j<i;++j){PairSearch p(g,i,j);Graph best{};if(!p.best(g,best,false)){complete=false;continue;}if(score(best)>initial)return;}
                std::cout<<(complete?"WITNESS ":"uncertified ")<<pi<<' '<<tr<<' ';print_graph(g);std::cout<<std::endl;
                if(complete)std::exit(0);
            };
            visit(visit,out[64],in[65]);
        }
    }while(std::next_permutation(perm.begin(),perm.end()));
    std::cout<<"summary perms "<<begin<<' '<<end<<" transforms "<<transforms<<" positive_transform "<<positive_transforms<<" positive_sets "<<raw_positive<<" rejected_by_Q6_repairs "<<basic_rejected<<" enumeration_caps "<<capsets<<std::endl;
    for(auto [k,v]:defect_hist)std::cout<<"D_hist "<<k<<' '<<v<<'\n';
    for(auto [k,v]:survival_hist)std::cout<<"survivors "<<k.first<<' '<<k.second<<' '<<v<<'\n';
}
