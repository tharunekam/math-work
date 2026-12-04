// Exact finite high-edge matching screen. No numerical relaxation or low-label bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <map>
#include <bitset>
using Wide=__int128_t;
struct Edge {int a,b;bool operator==(const Edge&) const = default;};
struct Counts {uint64_t scopes=0,matchings=0,m0=0,m1=0,m2=0,three=0;};
std::vector<Edge> seed,dropped,chosen;
std::vector<int> base_o,base_i,outs,ins;
std::vector<bool> used;
std::vector<std::vector<Wide>> weight;
Wide scale=1,target0=0; Counts counts;
std::string mode="all";
std::bitset<83> allowed[83];
Wide with_factor(Wide v,int x){return v/std::gcd((int)(v%x),x)*x;}
void print_edges(const std::vector<Edge>& es){std::cout<<'[';for(size_t i=0;i<es.size();++i){if(i)std::cout<<',';std::cout<<'['<<es[i].a<<','<<es[i].b<<']';}std::cout<<']';}
void print_list(const std::vector<int>& xs,int omit){bool comma=false;std::cout<<'[';for(int x:xs)if(x!=omit){if(comma)std::cout<<',';std::cout<<x;comma=true;}std::cout<<']';}
void endpoint(int source,int sink,const std::vector<int>& fw,const std::vector<int>& rv){
 ++counts.m2; counts.three+=fw.size()-(sink>=0)+rv.size()-(source>=0)==3;
 std::cout<<"{\"kind\":\"moment_survivor\",\"release\":";print_edges(dropped);std::cout<<",\"hh\":";print_edges(chosen);
 std::cout<<",\"source\":"<<(source<0?"null":std::to_string(source))<<",\"sink\":"<<(sink<0?"null":std::to_string(sink))<<",\"forward\":";print_list(fw,sink);std::cout<<",\"reverse\":";print_list(rv,source);std::cout<<"}\n";
}
void inspect(Wide sum0){
 ++counts.matchings;if(sum0!=target0)return;++counts.m0;
 // For the five authenticated rows, at most nine matching plus three old jumps of length <=82.
 // even multiplying by 165^2 and ten terms fits signed int128 with room to spare.
 Wide local=1;for(Edge e:chosen)local=with_factor(local,std::abs(e.b-e.a));
 for(Edge e:dropped)if(std::min(e.a,e.b)>=0)local=with_factor(local,std::abs(e.b-e.a));
 Wide m1=4*local*(int(outs.size())-int(ins.size())),m2=0;
 for(Edge e:chosen){Wide r=local/(e.b-e.a);m1+=r*(e.b+e.a);m2+=r*(e.a+e.b)*(e.a+e.b);}
 for(Edge e:dropped){if(std::min(e.a,e.b)>=0){Wide r=local/(e.b-e.a);m1-=r*(e.b+e.a);m2-=r*(e.a+e.b)*(e.a+e.b);}
 else {int sign=e.a>=0?1:-1,u=std::max(e.a,e.b);m1-=4*local*sign;m2-=16*local*sign*u;}}
 // Mixed high endpoints change the surplus of new long orientations by ±1.
 bool balanced=mode!="mixed" && m1==0;
 bool high_source_only=(mode!="balanced" && m1+4*local==0);
 bool high_sink_only=(mode!="balanced" && m1-4*local==0);
 if(!balanced&&!high_source_only&&!high_sink_only)return;
 ++counts.m1;std::vector<int> fw,rv;
 for(int u:outs)if(std::none_of(chosen.begin(),chosen.end(),[&](Edge e){return e.a==u;}))fw.push_back(u);
 for(int u:ins)if(!used[u])rv.push_back(u);
 m2+=16*local*(std::accumulate(fw.begin(),fw.end(),0)-std::accumulate(rv.begin(),rv.end(),0));
 if(balanced){
    if(!m2)endpoint(-1,-1,fw,rv);
    for(int source:rv)for(int sink:fw)if(source!=sink && !(m2+16*local*(source-sink)))endpoint(source,sink,fw,rv);
 }
 if(high_source_only)for(int source:rv)if(!(m2+16*local*source))endpoint(source,-1,fw,rv);
 if(high_sink_only)for(int sink:fw)if(!(m2-16*local*sink))endpoint(-1,sink,fw,rv);
}
void recur(size_t idx,Wide sum0){if(idx==outs.size()){inspect(sum0);return;}recur(idx+1,sum0);int a=outs[idx];for(int b:ins){Edge e{a,b};if(used[b]||!allowed[a][b])continue;used[b]=true;chosen.push_back(e);recur(idx+1,sum0+weight[a][b]);chosen.pop_back();used[b]=false;}}
// Long poles are integers. Half-integer pole residues depend only on high-to-high arcs.
// At each odd endpoint sum enumerate all subsets of its at most min(|O|,|I|) arcs.
// Any crossing arc not in such an exact residue cover is inadmissible.
bool prune_odd_groups(){
    std::map<int,std::vector<Edge>> groups;
    std::map<int,Wide> goal;
    for(Edge e:dropped)if(std::min(e.a,e.b)>=0 && (e.a+e.b)%2)goal[e.a+e.b]+=weight[e.a][e.b];
    for(int a:outs)for(int b:ins){
        Edge e{a,b};
        bool available=(a!=b && std::find(dropped.begin(),dropped.end(),e)==dropped.end());
        allowed[a][b]=available;
        if(available&&(a+b)%2)groups[a+b].push_back(e);
    }
    for(auto [p,q]:goal)if(q!=0 && groups[p].empty())return false;
    for(auto const& [p,arcs]:groups){
        unsigned usable=0;bool feasible=false;
        for(unsigned mask=0;mask<(1U<<arcs.size());mask++){
            Wide sum=0;bool digon=false;
            for(size_t i=0;i<arcs.size();i++)if(mask&(1U<<i)){
                Edge e=arcs[i];sum+=weight[e.a][e.b];
                for(size_t j=0;j<i;j++)if((mask&(1U<<j)) && arcs[j].a==e.b && arcs[j].b==e.a)digon=true;
            }
            if(!digon && sum==goal[p]){usable|=mask;feasible=true;}
        }
        if(!feasible)return false;
        for(size_t i=0;i<arcs.size();i++)if(!(usable&(1U<<i)))allowed[arcs[i].a][arcs[i].b]=false;
    }
    return true;
}
void screen(){
    ++counts.scopes;outs=base_o;ins=base_i;target0=0;
    for(Edge e:dropped){if(e.a>=0)outs.push_back(e.a);if(e.b>=0)ins.push_back(e.b);if(std::min(e.a,e.b)>=0)target0+=weight[e.a][e.b];}
    if(prune_odd_groups())recur(0,0);
}
void scope(size_t i,int k){if(k==0){screen();return;}for(size_t j=i;j+k<=seed.size();++j){dropped.push_back(seed[j]);scope(j+1,k-1);dropped.pop_back();}}
int main(int argc,char**argv){int releases=argc>1?std::stoi(argv[1]):2;if(releases<0||releases>3)return 2;int c,no,ni,nedges;std::cin>>c>>no>>ni>>nedges;if(c!=77||no>12||ni>12||nedges>100)return 2; if(argc>3)mode=argv[3];
 for(int j=0,x;j<no;++j){std::cin>>x;base_o.push_back(x);}for(int j=0,x;j<ni;++j){std::cin>>x;base_i.push_back(x);}for(int j=0;j<nedges;++j){Edge e;std::cin>>e.a>>e.b;seed.push_back(e);}
 int radius=c+5;for(int i=1;i<=radius;++i)scale=with_factor(scale,i);used.resize(radius+1);weight.resize(radius+1,std::vector<Wide>(radius+1));for(int a=0;a<=radius;++a)for(int b=0;b<=radius;++b)if(a!=b)weight[a][b]=scale/(b-a);
 if(argc>2 && std::stoi(argv[2])>=0 && releases>0){int first=std::stoi(argv[2]);if(first<0||first+releases>int(seed.size()))return 2;dropped.push_back(seed[first]);scope(first+1,releases-1);}else scope(0,releases);std::cout<<"{\"kind\":\"summary\",\"release_count\":"<<releases<<",\"scopes\":"<<counts.scopes<<",\"matchings_excluding_restored_high_arcs\":"<<counts.matchings<<",\"moment_0\":"<<counts.m0<<",\"moments_0_1\":"<<counts.m1<<",\"moments_0_1_2_by_endpoints\":"<<counts.m2<<",\"three_bridge_survivors\":"<<counts.three<<"}\n";}
