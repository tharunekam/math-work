#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long; using R=array<int,4>; using B=bitset<182>;
// Coordinates a,u,v,w. Six basis entries a,3a,5a,u,v,w.
R project(array<int,6> c){return {c[0]+3*c[1]+5*c[2],c[3],c[4],c[5]};}
R canonical(R q){int g=0;for(int x:q)g=gcd(g,abs(x));if(!g)return q;for(int &x:q)x=abs(x)/g;sort(q.begin()+1,q.end());return q;}
vector<pair<R,unsigned>> T;set<R> Qs;
void inventory(){for(int n=0;n<729;n++){int t=n;array<int,6> c{};unsigned zeros=0;for(int i=0;i<6;i++){c[i]=t%3-1;t/=3;if(!c[i])zeros|=1U<<i;}T.push_back({project(c),zeros});}for(int n=0;n<117649;n++){int t=n;array<int,6> c{};for(int &x:c){x=t%7-3;t/=7;}R q=canonical(project(c));if(q==R{}||accumulate(q.begin(),q.end(),0)%2)continue;Qs.insert(q);}}
// Exact scalar encoding on the relevant box: every 6-coordinate row |c_i|<=3
// maps to |v_a|<=27, |v_i|<=3. Eliminating pivot q_p yields coordinates
// |q_p v_i - q_i v_p|<=1458. Base 4096 ensures leading-term domination.
array<I,4> encoding(R q){int p=0;while(!q[p])++p;array<I,4>b{};I t=1;for(int i=0;i<4;i++)if(i!=p){b[i]=q[p]*t;b[p]-=q[i]*t;t*=4096;}return b;}
I dot(R v,array<I,4>b){I x=0;for(int i=0;i<4;i++)x+=v[i]*b[i];return x;}
struct G{vector<I> V;vector<B>A;};
bool graph(R q,G&g){auto b=encoding(q);map<I,unsigned> span;set<I>vals;for(auto [v,z]:T){I x=dot(v,b);if(!x&&z!=63)return false;if(z)span[x]|=z;if((6-__builtin_popcount(z))%2&&x>0)vals.insert(x);}for(I x:{b[0],3*b[0],5*b[0],b[1],b[2],b[3]})if(vals.erase(abs(x))!=1)abort();g.V.assign(vals.begin(),vals.end());int n=g.V.size();g.A.assign(n,{});auto mask=[&](I x){auto i=span.find(x);return i==span.end()?0U:i->second;};vector<unsigned>m;for(I x:g.V)m.push_back(mask(x));for(int i=0;i<n;i++)for(int j=0;j<i;j++){unsigned s=m[i]|m[j];if(s!=63)s|=mask(g.V[i]+g.V[j]);if(s!=63)s|=mask(g.V[i]-g.V[j]);if(s==63){g.A[i].set(j);g.A[j].set(i);}}return true;}
long long nodes=0;vector<int>wit;
bool dfs(const G&g,B P,int d,int target){nodes++;if(d==target)return true;if(d+(int)P.count()<target)return false;vector<int>o,k;B U=P;int color=0;while(U.any()){color++;B C=U;while(C.any()){int v=C._Find_first();U.reset(v);C.reset(v);C&=~g.A[v];o.push_back(v);k.push_back(color);}}for(int i=(int)o.size()-1;i>=0;i--){if(d+k[i]<target)return false;int v=o[i];wit.push_back(v);if(dfs(g,P&g.A[v],d+1,target))return true;wit.pop_back();P.reset(v);}return false;}
int main(){inventory();int deg=0,excluded=0,surv=0;for(R q:Qs){G g;if(!graph(q,g)){deg++;continue;}B P;for(int i=0;i<(int)g.V.size();i++)P.set(i);wit.clear();if(!dfs(g,P,0,32)){excluded++;continue;}surv++;for(int x:q)cout<<x<<' ';cout<<g.V.size()<<' ';for(int i:wit)cout<<g.V[i]<<' ';cout<<'\n';}cerr<<"rows="<<Qs.size()<<" degenerate="<<deg<<" excluded="<<excluded<<" survivors="<<surv<<" nodes="<<nodes<<'\n';return 0;}
