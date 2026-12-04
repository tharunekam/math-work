#define main pair_main
#include "triple_rank3.cpp"
#undef main
#include <unordered_map>
#include <unordered_set>
using V3=array<int,3>;
constexpr I BASE=4096;
constexpr unsigned FULL=(1<<15)-1;
I encode(V3 v){return v[0]+BASE*v[1]+BASE*BASE*v[2];}
V3 decode(I x){V3 v{};for(int i=0;i<3;i++){I r=x%BASE;if(r>=BASE/2)r-=BASE;if(r< -BASE/2)r+=BASE;v[i]=r;x=(x-r)/BASE;}if(x)abort();return v;}
I direction(I x){V3 v=decode(x);int g=0;for(int a:v)g=gcd(g,abs(a));if(!g)return 0;for(int &a:v)a/=g;return abs(encode(v));}
struct H{G g; vector<unsigned> single;vector<vector<unsigned>> pair; vector<vector<B>> bad;unordered_map<I,unsigned> odd,even,cache;vector<std::pair<I,unsigned>> oddbasis;unordered_set<I> shortdir;long long triples=0,forbidden=0,hypernodes=0;};
unsigned lookup(const unordered_map<I,unsigned>&m,I x){auto it=m.find(x);return it==m.end()?0:it->second;}
unsigned triplebad(H&h,I sum){sum=abs(sum);auto it=h.cache.find(sum);if(it!=h.cache.end())return it->second;unsigned bad=0;for(auto [y,m]:h.oddbasis){if((bad&m)==m)continue;I d=sum-y;if(!d||!h.shortdir.count(direction(d)))bad|=m;if(bad==FULL)break;}h.cache[sum]=bad;return bad;}
void prepare(R q,H&h){auto b=encoding(q);vector<unsigned> complements;for(unsigned m=0;m<64;m++)if(__builtin_popcount(m)==4)complements.push_back(m);for(auto [v,z]:T){unsigned s=63^z;unsigned mask=0;for(int i=0;i<15;i++)if((s&complements[i])==s)mask|=1u<<i;if(!mask)continue;I x=dot(v,b);if(__builtin_popcount(s)%2)h.odd[x]|=mask;else h.even[x]|=mask;}for(auto [x,m]:h.odd)h.oddbasis.push_back({x,m});sort(h.oddbasis.begin(),h.oddbasis.end());for(int n=0;n<117649;n++){int t=n;array<int,6> c{};for(int &x:c){x=t%7-3;t/=7;}I x=dot(project(c),b);if(x)h.shortdir.insert(direction(x));}int n=h.g.V.size();h.single.resize(n);h.pair.assign(n,vector<unsigned>(n));h.bad.assign(n,vector<B>(n));for(int i=0;i<n;i++)h.single[i]=lookup(h.odd,h.g.V[i]);for(int i=0;i<n;i++)for(int j=0;j<i;j++)h.pair[i][j]=h.pair[j][i]=lookup(h.even,h.g.V[i]+h.g.V[j])|lookup(h.even,h.g.V[i]-h.g.V[j]);
// Every bad mask refers to the 15 choices of 4 basis points; a clear bit means
// no possible even-support relation survives the exact quotient/short-row tests.
for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(h.g.A[i][j]){B K=h.g.A[i]&h.g.A[j];for(int k=K._Find_first();k<j;k=K._Find_next(k)){h.triples++;unsigned m=h.single[i]|h.single[j]|h.single[k]|h.pair[i][j]|h.pair[i][k]|h.pair[j][k];I a=h.g.V[i],b=h.g.V[j],c=h.g.V[k];if(m!=FULL)m|=triplebad(h,a+b+c);if(m!=FULL)m|=triplebad(h,a+b-c);if(m!=FULL)m|=triplebad(h,a-b+c);if(m!=FULL)m|=triplebad(h,a-b-c);if(m!=FULL){h.forbidden++;h.bad[i][j].set(k);h.bad[i][k].set(j);h.bad[j][k].set(i);h.bad[j][i].set(k);h.bad[k][i].set(j);h.bad[k][j].set(i);}}}}
vector<int> chosen;
bool hyperdfs(H&h,B P,int target){h.hypernodes++;int d=chosen.size();if(d==target)return true;if(d+(int)P.count()<target)return false;vector<int>o,k;B U=P;int color=0;while(U.any()){color++;B C=U;while(C.any()){int v=C._Find_first();U.reset(v);C.reset(v);C&=~h.g.A[v];o.push_back(v);k.push_back(color);}}for(int i=(int)o.size()-1;i>=0;i--){if(d+k[i]<target)return false;int v=o[i];B next=P&h.g.A[v];for(int w:chosen)next&=~h.bad[v][w];chosen.push_back(v);if(hyperdfs(h,next,target))return true;chosen.pop_back();P.reset(v);}return false;}
int main(int argc,char**argv){inventory();int deg=0,excluded=0,surv=0,idx=0;for(R q:Qs){int id=idx++;if(argc>1&&id<atoi(argv[1]))continue;if(argc>2&&id>=atoi(argv[2]))break;H h;if(!graph(q,h.g)){deg++;continue;}prepare(q,h);B P;for(int i=0;i<(int)h.g.V.size();i++)P.set(i);chosen.clear();bool hit=hyperdfs(h,P,32);if(hit)surv++;else excluded++;cout<<id<<' ';for(int x:q)cout<<x<<' ';cout<<"v="<<h.g.V.size()<<" triples="<<h.triples<<" forbidden="<<h.forbidden<<" cache="<<h.cache.size()<<" nodes="<<h.hypernodes<<" hit="<<hit; if(hit){cout<<" witness=";for(int i:chosen)cout<<h.g.V[i]<<',';}cout<<endl;}cerr<<"rows="<<Qs.size()<<" degenerate="<<deg<<" excluded="<<excluded<<" survivors="<<surv<<'\n';}
