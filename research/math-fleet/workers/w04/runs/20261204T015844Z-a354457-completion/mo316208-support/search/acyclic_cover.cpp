// Algorithm X with rollback connectivity; every partial selected edge set has in/out degrees <=1.
#include <algorithm>
#include <chrono>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Row {int tile,source,sink;vector<int> cols;vector<pair<int,int>> edges;};
struct Node {int l,r,u,d,c,row;};
vector<Row> rows;vector<Node> nodes;vector<int> siz,parents,rank_size,undo_log,chosen; long long visits=0; int src=-1,sink=-1;bool timeout=false;
chrono::steady_clock::time_point stop;
int find_root(int x){while(x!=parents[x])x=parents[x];return x;}
bool link_edge(int a,int b){a=find_root(a);b=find_root(b);if(a==b)return false;if(rank_size[a]<rank_size[b])swap(a,b);undo_log.push_back(b);parents[b]=a;rank_size[a]+=rank_size[b];return true;}
void rollback(size_t n){while(undo_log.size()>n){int b=undo_log.back();undo_log.pop_back();rank_size[parents[b]]-=rank_size[b];parents[b]=b;}}
void cover(int c){nodes[nodes[c].l].r=nodes[c].r;nodes[nodes[c].r].l=nodes[c].l;for(int i=nodes[c].d;i!=c;i=nodes[i].d)for(int j=nodes[i].r;j!=i;j=nodes[j].r){nodes[nodes[j].u].d=nodes[j].d;nodes[nodes[j].d].u=nodes[j].u;--siz[nodes[j].c];}}
void uncover(int c){for(int i=nodes[c].u;i!=c;i=nodes[i].u)for(int j=nodes[i].l;j!=i;j=nodes[j].l){++siz[nodes[j].c];nodes[nodes[j].u].d=j;nodes[nodes[j].d].u=j;}nodes[nodes[c].l].r=c;nodes[nodes[c].r].l=c;}
bool search(){if(timeout)return false;if((++visits&2047)==0 && chrono::steady_clock::now()>=stop){timeout=true;return false;}if(nodes[0].r==0)return src!=sink;int best=nodes[0].r;for(int h=nodes[best].r;h;h=nodes[h].r)if(siz[h]<siz[best])best=h;if(!siz[best])return false;cover(best);
 for(int k=nodes[best].d;k!=best;k=nodes[k].d){const int id=nodes[k].row;const Row &r=rows[id];if((r.source>=0&&r.source==sink)||(r.sink>=0&&r.sink==src))continue;size_t pos=undo_log.size();bool acyclic=true;for(auto[a,b]:r.edges)if(!link_edge(a,b)){acyclic=false;break;}
 if(acyclic){int oldsrc=src,oldsk=sink;if(r.source>=0)src=r.source;if(r.sink>=0)sink=r.sink;chosen.push_back(id);for(int j=nodes[k].r;j!=k;j=nodes[j].r)cover(nodes[j].c);if(search())return true;for(int j=nodes[k].l;j!=k;j=nodes[j].l)uncover(nodes[j].c);chosen.pop_back();src=oldsrc;sink=oldsk;}rollback(pos);if(timeout)break;}
 uncover(best);return false;}
int main(int argc,char**argv){int seconds=argc>1?stoi(argv[1]):30,seed=argc>2?stoi(argv[2]):1;int nc,nv,nr;cin>>nc>>nv>>nr;parents.resize(nv);iota(parents.begin(),parents.end(),0);rank_size.assign(nv,1);nodes.resize(nc+1);siz.resize(nc+1);
 for(int i=0;i<=nc;i++)nodes[i]={(i+nc)%(nc+1),(i+1)%(nc+1),i,i,i,-1};for(int i=0;i<nr;i++){Row r;int n,e;cin>>r.tile>>r.source>>r.sink>>n;while(n--){int x;cin>>x;r.cols.push_back(x+1);}cin>>e;while(e--){int a,b;cin>>a>>b;r.edges.emplace_back(a,b);}rows.push_back(r);}mt19937 gen(seed);shuffle(rows.begin(),rows.end(),gen);
 for(int i=0;i<nr;i++){const auto&cs=rows[i].cols;int p=nodes.size(),n=cs.size();for(int j=0;j<n;j++){int c=cs[j],k=nodes.size();nodes.push_back({p+(j+n-1)%n,p+(j+1)%n,nodes[c].u,c,c,i});nodes[nodes[c].u].d=k;nodes[c].u=k;++siz[c];}}
 stop=chrono::steady_clock::now()+chrono::seconds(seconds);bool found=search();cout<<"{\"status\":\""<<(found?"candidate":timeout?"time_limit":"unsat")<<"\",\"nodes\":"<<visits<<",\"seed\":"<<seed<<",\"source\":"<<src<<",\"sink\":"<<sink<<",\"tile_indices\":[";bool comma=false;for(int id:chosen)if(rows[id].tile>=0){if(comma)cout<<',';cout<<rows[id].tile;comma=true;}cout<<"]}\n";}
