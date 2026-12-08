#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int q=27,N=q*q,W=(N+63)/64;
using U=uint64_t;
struct Bits {array<U,W> a{}; void set(int i){a[i/64]|=U(1)<<(i%64);} void del(int i){a[i/64]&=~(U(1)<<(i%64));} int first()const{for(int i=0;i<W;i++)if(a[i])return 64*i+__builtin_ctzll(a[i]);return -1;} Bits operator&(const Bits& b)const{Bits c;for(int i=0;i<W;i++)c.a[i]=a[i]&b.a[i];return c;} void merge(const Bits& b){for(int i=0;i<W;i++)a[i]|=b.a[i];} void remove(const Bits& b){for(int i=0;i<W;i++)a[i]&=~b.a[i];}};
int mod(int x){return (x%3+3)%3;} int enc(int x,int y,int z){return mod(x)+3*mod(y)+9*mod(z);} int mul(int a,int b){int u[3]={a%3,a/3%3,a/9},v[3]={b%3,b/3%3,b/9},w[5]={};for(int i=0;i<3;i++)for(int j=0;j<3;j++)w[i+j]+=u[i]*v[j];for(int i=4;i>=3;i--){w[i-3]+=w[i];w[i-2]+=w[i];}return enc(w[0],w[1],w[2]);} int sub(int a,int b){return enc(a%3-b%3,a/3%3-b/3%3,a/9-b/9);}
using Mask=uint32_t; Mask bit(int x){assert(x>0&&x<27);return Mask(1)<<(x-1);} bool has(Mask m,int x){return x>0&&(m&bit(x));}
struct Rep{Mask m;int weight;}; vector<Rep> reps; vector<bool> seen(1u<<26);int M[q][q],S[q][q];
void genPalettes(Mask m,int next,int left){if(left){for(int a=next;a<=q-left;a++)genPalettes(m|bit(a),a+1,left-1);return;}if(seen[m])return;vector<Mask> orbit;for(int f=0;f<3;f++){for(int s=1;s<q;s++){Mask z=0;for(int a=1;a<q;a++)if(has(m,a)){int b=a;for(int k=0;k<f;k++)b=M[M[b][b]][b];z|=bit(M[s][b]);}orbit.push_back(z);}}sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());for(auto z:orbit){assert(!seen[z]);seen[z]=true;}reps.push_back({m,int(orbit.size())});}
Bits layers[N][q],adj[N];int norm[N];unsigned char diff[N][N];
long long nodes, tested,bad; int maxN,minRare;vector<int> path; bool exhausted; constexpr long long budget=1000000;
// A triangle of spokes is necessary for three neighbors at a single norm.
bool sparse(int d){Bits a=layers[0][d];int i;while((i=a.first())>=0){a.del(i);Bits b=a&adj[i];int j;while((j=b.first())>=0){b.del(j);if((b&adj[j]).first()>=0)return false;}}return true;}
int pop(Bits a){int k=0;for(U x:a.a)k+=__builtin_popcountll(x);return k;}
int color_bound(Bits rem){int colors=0;while(rem.first()>=0){++colors;Bits a=rem;int v;while((v=a.first())>=0){rem.del(v);a.del(v);a.remove(adj[v]);}}return colors;}
Mask currentPalette;
long long unsafe, certified, maxReps;
// Pseudoforest test: each connected component contains at most one cycle.
// Then every induced subgraph has at most one edge per vertex in total.
bool universally_rare(const vector<int>& a,int d){
 int n=a.size(); vector<int> par(n),e(n,0),v(n,1); for(int i=0;i<n;i++)par[i]=i;
 auto root=[&](int x){while(par[x]!=x)x=par[x];return x;};
 int edges=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(diff[a[i]][a[j]]==d){++edges;int x=root(i),y=root(j);if(x!=y){par[y]=x;e[x]+=e[y];v[x]+=v[y];}++e[x];}
 if(edges<=16)return true;
 for(int i=0;i<n;i++)if(par[i]==i&&e[i]>v[i])return false;
 return true;
}
void threshold(Bits P,Bits X=Bits{}){
 if(exhausted)return;if(++nodes>budget){exhausted=true;return;}
 if(int(path.size())+pop(P)<15 || int(path.size())+color_bound(P)<15)return;
 if(P.first()<0){if(X.first()>=0)return; ++tested;vector<int> a{0};a.insert(a.end(),path.begin(),path.end());maxN=max(maxN,int(a.size()));int safe=0;for(int d=1;d<q;d++)if(has(currentPalette,d)&&universally_rare(a,d))++safe;minRare=min(minRare,safe);if(safe>=2){++certified;}else{++unsafe;cout<<"UNCLOSED maximal "<<a.size()<<" safe "<<safe<<" vertices";for(int z:a)cout<<" "<<z;cout<<endl;}return;}
 Bits PX=P;PX.merge(X);int pivot=-1,best=-1,w;while((w=PX.first())>=0){PX.del(w);int k=pop(P&adj[w]);if(k>best){best=k;pivot=w;}}
 Bits cand=P;assert(pivot>=0);cand.remove(adj[pivot]);int v;while((v=cand.first())>=0){cand.del(v);path.push_back(v);threshold(P&adj[v],X&adj[v]);path.pop_back();P.del(v);X.set(v);if(exhausted)return;}
}
int main(int argc,char**argv){if(argc!=4)return 2;int form=stoi(argv[1]),lo=stoi(argv[2]),hi=stoi(argv[3]);if(form<0||form>1||lo<0||hi<=lo)return 2;for(int a=0;a<q;a++)for(int b=0;b<q;b++){M[a][b]=mul(a,b);S[a][b]=sub(a,b);}genPalettes(0,1,8);long long all=0;for(auto r:reps)all+=r.weight;assert(all==1562275&&reps.size()==20049&&hi<=int(reps.size()));for(int a=0;a<N;a++){int x=a/q,y=a%q;norm[a]=form?S[M[x][x]][M[2][M[y][y]]]:M[x][y];}for(int a=0;a<N;a++)for(int b=0;b<N;b++){int d=norm[q*S[a/q][b/q]+S[a%q][b%q]];diff[a][b]=d;layers[a][d].set(b);}long long totalWeight=0,totalNodes=0,totalTested=0,totalBad=0;int largest=0,minR=q;long long sparseReps=0,sparseWeight=0,unfinished=0,unfinishedWeight=0;for(int i=lo;i<hi;i++){auto r=reps[i];totalWeight+=r.weight;Bits V;for(int d=1;d<q;d++)if(has(r.m,d))V.merge(layers[0][d]);for(int a=0;a<N;a++)if((V.a[a/64]>>(a%64))&1){adj[a]=Bits{};for(int d=1;d<q;d++)if(has(r.m,d))adj[a].merge(layers[a][d]);adj[a]=adj[a]&V;}int sp=0;for(int d=1;d<q;d++)if(has(r.m,d)&&sparse(d))++sp;if(sp>=2){++sparseReps;sparseWeight+=r.weight;continue;}// Every exact-eight palette configuration realizes every label. Translate one
// endpoint to zero and use an isometry transitive on its nonzero norm circle.
// Thus it suffices to retain a fixed edge of any selected palette label.
int fixed=-1,bestCap=N+1;Bits U;
for(int d=1;d<q;d++)if(has(r.m,d)){int v=layers[0][d].first();assert(v>=0);Bits C=V&adj[v];int cap=0;for(auto x:C.a)cap+=__builtin_popcountll(x);if(cap<bestCap){bestCap=cap;fixed=v;U=C;}}
assert(fixed>=0);nodes=tested=bad=unsafe=certified=0;maxN=0;minRare=q;path={fixed};currentPalette=r.m;exhausted=false;threshold(U);bad=unsafe;if(exhausted){++unfinished;unfinishedWeight+=r.weight;cout<<"UNFINISHED "<<i<<" mask "<<r.m<<" weight "<<r.weight<<" nodes "<<nodes<<endl;continue;}totalNodes+=nodes;totalTested+=tested;totalBad+=bad;largest=max(largest,maxN);minR=min(minR,minRare);if(tested)cout<<"large "<<i<<" mask "<<r.m<<" weight "<<r.weight<<" tested "<<tested<<" unclosed "<<bad<<" max "<<maxN<<" universallyRare "<<minRare<<endl;}
cout<<"COMPLETE form "<<form<<" lo "<<lo<<" hi "<<hi<<" weight "<<totalWeight<<" nodes "<<totalNodes<<" tested "<<totalTested<<" unclosed "<<totalBad<<" max "<<largest<<" universallyRare "<<minR<<" sparseReps "<<sparseReps<<" sparseWeight "<<sparseWeight<<" unfinished "<<unfinished<<" unfinishedWeight "<<unfinishedWeight<<endl;}
