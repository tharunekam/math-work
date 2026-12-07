// Independent rank-two verifier. Input is the parity-feasible primitive wedge inventory.
// Uses a different projection pivot, encoding, subset-sum construction and clique decision.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;using B=bitset<182>;using W=array<int,15>;
struct Graph{vector<I> v;vector<B>a;};
array<I,6> projection(W w){int p[6][6]={},k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){p[i][j]=w[k++];p[j][i]=-p[i][j];}int a=-1,b=-1;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(p[i][j]%2){a=i;b=j;}if(a<0)abort();int sa=0,sb=0;array<I,6> v{};I e=1;for(int i=0;i<6;i++)if(i!=a&&i!=b){v[i]=p[a][b]*e;v[a]+=p[b][i]*e;v[b]-=p[a][i]*e;e*=512;sa+=p[a][i];sb+=p[b][i];}if(!(sa%2&&sb%2))abort();return v;}
vector<I> subsums(array<I,6>b,int omit){vector<I>S{0};for(int i=0;i<6;i++)if(i!=omit){int n=S.size();for(int j=0;j<n;j++)S.push_back(S[j]+b[i]);}return S;}
bool build(W w,Graph&g){auto b=projection(w);auto sums=subsums(b,-1);sort(sums.begin(),sums.end());if(adjacent_find(sums.begin(),sums.end())!=sums.end())return false;vector<pair<I,int>> x{{0,0}};for(I z:b){int n=x.size();for(int j=0;j<n;j++){x.emplace_back(x[j].first+z,x[j].second^1);x.emplace_back(x[j].first-z,x[j].second^1);}}for(auto [z,odd]:x)if(odd&&z>0&&find_if(b.begin(),b.end(),[&](I y){return abs(y)==z;})==b.end())g.v.push_back(z);sort(g.v.begin(),g.v.end());g.v.erase(unique(g.v.begin(),g.v.end()),g.v.end());unordered_map<I,int> mask;mask.reserve(2048);for(int i=0;i<6;i++){auto S=subsums(b,i);for(I s:S)for(I t:S)mask[s-t]|=1<<i;}auto get=[&](I z){auto it=mask.find(z);return it==mask.end()?0:it->second;};int n=g.v.size();g.a.assign(n,{});vector<int> m;for(I z:g.v)m.push_back(get(z));for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((m[i]|m[j]|get(g.v[i]+g.v[j])|get(g.v[i]-g.v[j]))==63){g.a[i].set(j);g.a[j].set(i);}return true;}
long long visits=0;
int pick(const Graph&g,B p){int best=-1,deg=-1;for(int v=p._Find_first();v<182;v=p._Find_next(v)){int z=(p&g.a[v]).count();if(z>deg){best=v;deg=z;}}return best;}
// Independent sets built in vertex order give an upper bound for every clique.
int color_bound(const Graph&g,B p,int stop){int n=0;while(p.any()){if(++n>=stop)return n;B q=p;while(q.any()){int v=q._Find_first();p.reset(v);q.reset(v);q&=~g.a[v];}}return n;}
bool has(const Graph&g,B p,int target){visits++;if(target<=0)return true;if((int)p.count()<target||color_bound(g,p,target)<target)return false;int v=pick(g,p);if(has(g,p&g.a[v],target-1))return true;p.reset(v);return has(g,p,target);}
int main(int argc,char**argv){ifstream in(argv[1]);ofstream out(argv[2]);W w;int n=0,deg=0,yes=0;while(in>>w[0]){for(int i=1;i<15;i++)if(!(in>>w[i]))abort();n++;Graph g;if(!build(w,g)){deg++;continue;}B p;for(int i=0;i<(int)g.v.size();i++)p.set(i);if(has(g,p,32)){yes++;for(int i=0;i<15;i++)out<<(i?" ":"")<<w[i];out<<'\n';}if(n%5000==0)cerr<<n<<" "<<deg<<" "<<yes<<" visits="<<visits<<'\n';}cout<<"planes="<<n<<" degenerate="<<deg<<" survivors="<<yes<<" visits="<<visits<<'\n';}
