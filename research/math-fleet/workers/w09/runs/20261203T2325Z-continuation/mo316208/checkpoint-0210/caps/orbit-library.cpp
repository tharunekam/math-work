#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using U=__uint128_t;
struct Row{int p;vector<pair<int,int>>es;U mask;int drift;};
int Q,limit,quota,seed,kinds;vector<Row>rows;vector<vector<int>>opt;vector<int>sel,nxt;long long nodes=0,hits=0;unordered_set<uint64_t>known;chrono::steady_clock::time_point until;mt19937 rng;
void dfs(U used,int drift,int covered){if(((++nodes&1023)==0&&chrono::steady_clock::now()>until)||(int)known.size()>=quota)return;
 if(covered==Q){if(drift!=-Q)return;hits++;uint64_t best=~uint64_t(0);for(int s=0;s<Q;s++){uint64_t h=1469598103934665603ULL;for(int i=0;i<Q;i++)h=(h^(nxt[(s+i)%Q]+400))*1099511628211ULL;best=min(best,h);}if(!known.insert(best).second)return;
 cout<<"Q "<<Q<<" "<<sel.size()<<"\n";for(int j:sel){auto&r=rows[j];cout<<r.p<<" "<<r.es.size();for(auto[a,b]:r.es)cout<<" "<<a<<" "<<b;cout<<"\n";}return;}
 int best=-1,nmin=1<<30;for(int b=0;b<2*Q;b++)if(!(used&(U(1)<<b))){int n=0;for(int j:opt[b])if(!(used&rows[j].mask)&&++n>=nmin)break;if(n<nmin){nmin=n;best=b;if(!n)return;}}
 for(int j:opt[best]){if((int)known.size()>=quota||chrono::steady_clock::now()>until)break;auto&r=rows[j];if(r.mask&used)continue;for(auto[a,b]:r.es)nxt[(r.p+a)%Q]=b-a;bool good=true;
  for(auto[a,b]:r.es){int x=(r.p+a)%Q,y=x,w=0;for(int t=0;t<Q&&nxt[y]!=9999;t++){w+=nxt[y];y=(y+nxt[y]+1000*Q)%Q;if(y==x){if(!w)good=false;break;}}if(!good)break;}
  if(good){sel.push_back(j);dfs(used|r.mask,drift+r.drift,covered+r.es.size());sel.pop_back();}for(auto[a,b]:r.es)nxt[(r.p+a)%Q]=9999;
 }
}
int main(){cin>>Q>>limit>>quota>>seed>>kinds;rng.seed(seed);opt.resize(2*Q);nxt.assign(Q,9999);for(int k=0;k<kinds;k++){int n;cin>>n;vector<pair<int,int>>es(n);int drift=0;for(auto&[a,b]:es){cin>>a>>b;drift+=b-a;}
 for(int p=0;p<Q;p++){U mask=0;bool good=true;for(auto[a,b]:es){U bits=(U(1)<<(2*((p+a)%Q)))|(U(2)<<(2*((p+b)%Q)));if(mask&bits){good=false;break;}mask|=bits;}if(!good)continue;int j=rows.size();rows.push_back({p,es,mask,drift});for(int b=0;b<2*Q;b++)if(mask&(U(1)<<b))opt[b].push_back(j);}}
 for(auto &x:opt)shuffle(x.begin(),x.end(),rng);until=chrono::steady_clock::now()+chrono::seconds(limit);dfs(0,0,0);cerr<<"q="<<Q<<" rows="<<rows.size()<<" nodes="<<nodes<<" covers="<<hits<<" periodic="<<known.size()<<"\n";
}
