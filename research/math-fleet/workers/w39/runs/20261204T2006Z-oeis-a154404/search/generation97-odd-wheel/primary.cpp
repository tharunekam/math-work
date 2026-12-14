// Adapted from W39 generation95 global.cpp (a3704966ef1ebe79a0259c53fef29911e5ac0238).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std; using U=uint64_t;using W=__uint128_t;
constexpr U center=1900000000000000ULL,lo=1808757749704855ULL,hi=1999999999999999ULL;
const vector<int> ps{3,5,7,11,13,17,19,23,29,31,37};
vector<U> sh;vector<vector<uint8_t>> rems;vector<int> r;U nodes=0,pruned=0,leaves=0;int limit;map<U,int> sol;
U crt(){U a=1,m=2;for(unsigned j=0;j<ps.size();j++){int p=ps[j],k=0;while((a+U(k)*m)%p!=U(r[j]))++k;assert(k<p);a+=U(k)*m;m*=p;}return a;}
void dfs(const vector<int>&S,int mask,U mass){++nodes;if(!mask){++leaves;assert(mass==1);if(int(S.size())<=limit)assert(sol.emplace(crt(),S.size()).second);return;}
 array<array<int,37>,11> counts{};array<int,11> maxs{};int sum=0,choice=-1;vector<int> js;
 for(unsigned j=0;j<ps.size();j++)if(mask>>j&1){js.push_back(j);for(int i:S)++counts[j][rems[j][i]];for(int a=0;a<ps[j];a++)maxs[j]=max(maxs[j],counts[j][a]);sum+=maxs[j];if(choice<0||maxs[j]>maxs[choice])choice=j;}
 int lower=int(S.size())-sum;if(lower>limit){pruned+=mass;return;}
 for(unsigned t=0;t+1<js.size();t+=2){int j=js[t],k=js[t+1],a=ps[j],b=ps[k];array<int,1369>C{};for(int i:S)++C[rems[j][i]*b+rems[k][i]];int mx=0;for(int u=0;u<a;u++)for(int v=0;v<b;v++)mx=max(mx,counts[j][u]+counts[k][v]-C[u*b+v]);lower+=maxs[j]+maxs[k]-mx;if(lower>limit){pruned+=mass;return;}}
 int j=choice,p=ps[j];for(int a=0;a<p;a++){r[j]=a;vector<int>T;T.reserve(S.size()-counts[j][a]);for(int i:S)if(rems[j][i]!=a)T.push_back(i);dfs(T,mask^(1<<j),mass/p);}}
int main(int argc,char**argv){assert(argc==2);limit=stoi(argv[1]);vector<U>f{0,1},c{1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);for(unsigned t=1;c.back()<=2*center;t++){assert(W(c.back())*(4*t-2)%(t+1)==0);c.push_back(W(c.back())*(4*t-2)/(t+1));}map<U,int> H;U upper=~U(0);for(unsigned s=2;s<f.size();s++)for(unsigned t=1;t<c.size();t++){U h=f[s]+c[t];if(h+3<=center)++H[h];else upper=min(upper,h+2);}assert(H.size()==2107&&H.rbegin()->first+4094==lo&&hi<=upper);int pairs=0;for(auto[h,k]:H){pairs+=k;if(h%2==0)sh.push_back(h);}assert(sh.size()==792&&pairs==2116);for(int p:ps){vector<uint8_t>v;for(U h:sh)v.push_back(h%p);rems.push_back(move(v));}r.resize(ps.size());vector<int>S;for(unsigned i=0;i<sh.size();i++)S.push_back(i);U total=1;for(int p:ps)total*=p;dfs(S,(1<<ps.size())-1,total);assert(pruned+leaves==total);cerr<<"classes "<<sol.size()<<" total "<<total<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<"\n";for(auto[n,k]:sol)cout<<n<<'\t'<<k<<'\n';}
