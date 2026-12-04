#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;using U=__uint128_t;U one(int b){return U(1)<<b;}U low(int n){return n==128?~U(0):one(n)-1;}int ctz(U x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}int pop(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
struct State{U o,i;int base,sink;vector<pair<int,int>>pre;};struct Row{U o,i,so,si;int pos,t,drift;};struct Task{int q;vector<Row>rs;vector<int>by[2][256];};
vector<vector<pair<int,int>>>shapes;vector<Task>tasks;vector<int>sel,nx;int budget,nodes,Q;long long degrees=0,windok=0,invalid=0;Task*task;State*state;chrono::steady_clock::time_point until;bool stop;
bool capture(){degrees++;int wsum=0;vector<char>visited(Q);vector<int>winds;for(int r=0;r<Q;r++)if(!visited[r]){int x=r,w=0;while(!visited[x]){visited[x]=1;w+=nx[x];x=(x+nx[x]+1024*Q)%Q;}if(!w||w%Q)return false;winds.push_back(w/Q);wsum+=w/Q;}if(wsum!=-1)return false;windok++;vector<pair<int,int>>per;int D=0;for(int j:sel){auto&r=task->rs[j];for(auto[a,b]:shapes[r.t]){per.emplace_back(a+r.pos,b+r.pos);D=max(D,abs(a-b));}}
 int B=state->base,sink=state->sink,H=B+(Q+5)*D+2*Q+150;vector<int>succ(H+1,-1),I(H+1),O(H+1),mark(H+1);auto insert=[&](int a,int b){if(a<=H)succ[a]=b,O[a]++;if(b<=H)I[b]++;};for(auto[a,b]:state->pre)insert(a,b);for(int p=B;p<=H;p+=Q)for(auto[a,b]:per)insert(p+a,p+b);for(int i=0;i<=H;i++)if(I[i]!=1||O[i]!=(i!=sink)){invalid++;return false;}
 for(int i=0;i<=H;i++){if(mark[i])continue;int u=i;while(u>=0&&u<=H&&!mark[u]){mark[u]=i+1;u=succ[u];}if(u>=0&&u<=H&&mark[u]==i+1)return false;}
 cout<<"CAP "<<B<<" "<<Q<<" "<<sink<<" "<<state->pre.size()<<" "<<per.size()<<"\n";for(auto[a,b]:state->pre)cout<<a<<" "<<b<<"\n";for(auto[a,b]:per)cout<<a<<" "<<b<<"\n";cout<<flush;return true;}
bool dfs(U o,U i,U so,U si,int cnt){if(++nodes>budget){stop=true;return false;}if(!cnt){return !o&&!i&&!so&&!si&&capture();}int best=1<<25,bk=-1,bv=-1;
 for(int stage=0;stage<2;stage++){
  bool shadow=stage==0;if(!shadow&&best<=3)break;
  for(int k=0;k<2;k++){U xx=shadow?(k?si:so):(k?i:o);while(xx){int b=ctz(xx)+(shadow?Q:0);xx&=xx-1;int n=0;for(int j:task->by[k][b]){auto&r=task->rs[j];if(!(r.o&~o)&&!(r.i&~i)&&!(r.so&~so)&&!(r.si&~si)&&++n>=best)break;}if(n<best){best=n;bk=k;bv=b;if(!n)return false;}}}
 }
 if(bk<0)return false;for(int j:task->by[bk][bv]){if(stop)break;auto&r=task->rs[j];if((r.o&~o)||(r.i&~i)||(r.so&~so)||(r.si&~si))continue;auto&es=shapes[r.t];bool good=true;for(auto[a,b]:es)nx[(a+r.pos)%Q]=b-a;
 for(auto[a,b]:es){int y=(a+r.pos)%Q,x=y,w=0;for(int k=0;k<Q&&nx[y]!=9999;k++){w+=nx[y];y=(y+nx[y]+1024*Q)%Q;if(y==x){if(!w)good=false;break;}}if(!good)break;}
 if(good){sel.push_back(j);if(dfs(o^r.o,i^r.i,so^r.so,si^r.si,cnt-es.size()))return true;sel.pop_back();}for(auto[a,b]:es)nx[(a+r.pos)%Q]=9999;
 }return false;}

int main(int argc,char**argv){int sz,seconds,seed,quota,nq;cin>>sz>>seconds>>budget>>seed>>quota>>nq;vector<int>qs(nq);for(int&q:qs)cin>>q;mt19937 rng(seed);for(int t=0;t<sz;t++){int k;cin>>k;vector<pair<int,int>>e(k);for(auto&[a,b]:e)cin>>a>>b;shapes.push_back(e);}vector<State>states;unordered_set<uint64_t>known;
 for(int j=1;j<argc;j++){ifstream fs(argv[j]);uint64_t lo,hi;int B,sink,k;while(fs>>lo>>hi>>B>>sink>>k){vector<pair<int,int>>pre(k);for(auto&[a,b]:pre)fs>>a>>b;U m=U(lo)|(U(hi)<<64);uint64_t hash=lo^(hi*0x9e3779b97f4a7c15ULL);if(!known.insert(hash).second)continue;State s{0,0,B,sink,pre};for(int p=0;p<64;p++){if(m&(U(1)<<(2*p)))s.o|=one(p);if(m&(U(2)<<(2*p)))s.i|=one(p);}states.push_back(s);}}
 for(int q:qs){Task tk;tk.q=q;for(int t=0;t<sz;t++)for(int p=0;p<q;p++){U o=0,i=0,so=0,si=0;bool ok=true;int drift=0;for(auto[a,b]:shapes[t]){a+=p;b+=p;U oa=one(a%q),ib=one(b%q);if((o&oa)||(i&ib)){ok=false;break;}o|=oa;i|=ib;drift+=b-a;for(int j=a-q;j>=0;j-=q)so|=one(j);for(int j=b-q;j>=0;j-=q)si|=one(j);}if(!ok)continue;int id=tk.rs.size();tk.rs.push_back({o,i,so,si,p,t,drift});for(int k:{0,1})for(int h:{0,1}){U a=h?(k?si:so):(k?i:o);while(a){int b=ctz(a);a&=a-1;tk.by[k][b+(h?q:0)].push_back(id);}}}for(auto &side:tk.by)for(auto&v:side)shuffle(v.begin(),v.end(),rng);tasks.push_back(move(tk));}
 vector<pair<int,int>>jobs;for(int i=0;i<(int)states.size();i++)for(int j=0;j<nq;j++)jobs.emplace_back(i,j);shuffle(jobs.begin(),jobs.end(),rng);until=chrono::steady_clock::now()+chrono::seconds(seconds);int done=0,closed=0,accepted=0;long long total=0;for(auto [i,j]:jobs){if(chrono::steady_clock::now()>=until||accepted>=quota)break;state=&states[i];task=&tasks[j];Q=task->q;nx.assign(Q,9999);sel.clear();stop=false;nodes=0;U mask=low(Q);bool good=dfs(mask,mask,state->o,state->i,Q);if(good)accepted++;if(!stop)closed++;done++;total+=nodes;}
 cout<<"END states="<<states.size()<<" jobs="<<jobs.size()<<" tried="<<done<<" resolved="<<closed<<" nodes="<<total<<" degree="<<degrees<<" nonzero="<<windok<<" invalid="<<invalid<<" accepted="<<accepted<<"\n";
}
