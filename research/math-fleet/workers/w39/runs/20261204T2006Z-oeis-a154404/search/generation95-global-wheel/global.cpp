#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;using W=__uint128_t;
const U center=U(1)<<51;
vector<int> ps{3,5,7,11,13,17,19,23,29,31};
vector<U> sh;vector<vector<uint8_t>> rems;vector<int> r;
U nodes=0,pruned=0,leaves=0;vector<U> visits(11),prunes(11);constexpr int limit=125;map<U,int> solutions;
U crt(){U a=1,m=2;for(int j=0;j<(int)ps.size();++j){int p=ps[j];int k=0;while((a+U(k)*m)%p!=U(r[j]))k++;assert(k<p);a+=U(k)*m;m*=p;}return a;}
void dfs(const vector<int>&S,int mask,U mass){
 ++nodes;visits[__builtin_popcount((unsigned)mask)]++;
 if(!mask){++leaves;assert(mass==1);int n=S.size();if(n<=limit)assert(solutions.emplace(crt(),n).second);return;}
 array<array<int,31>,10> counts{};array<int,10> maxs{};int sum=0,choice=-1;
 for(int j=0;j<(int)ps.size();++j)if(mask>>j&1){for(int i:S)++counts[j][rems[j][i]];int mx=0;for(int a=0;a<ps[j];a++)mx=max(mx,counts[j][a]);maxs[j]=mx;sum+=mx;if(choice<0||mx>maxs[choice])choice=j;}
 int lower=int(S.size())-sum;
 if(lower>limit){pruned+=mass;prunes[__builtin_popcount((unsigned)mask)]++;return;}
 // A disjoint pair of remaining coordinates deletes at most its exact maximum union.
 vector<int> js;for(int j=0;j<(int)ps.size();j++)if(mask>>j&1)js.push_back(j);
 for(unsigned t=0;t+1<js.size();t+=2){int j=js[t],k=js[t+1];int a=ps[j],b=ps[k];array<int,961>C{};for(int i:S)C[rems[j][i]*b+rems[k][i]]++;int mx=0;for(int u=0;u<a;u++)for(int v=0;v<b;v++)mx=max(mx,counts[j][u]+counts[k][v]-C[u*b+v]);lower+=maxs[j]+maxs[k]-mx;if(lower>limit){pruned+=mass;prunes[__builtin_popcount((unsigned)mask)]++;return;}}
 int j=choice,p=ps[j];vector<int> order(p);for(int a=0;a<p;a++)order[a]=a;sort(order.begin(),order.end(),[&](int a,int b){return counts[j][a]>counts[j][b];});
 for(int a:order){r[j]=a;vector<int> T;T.reserve(S.size()-counts[j][a]);for(int i:S)if(rems[j][i]!=a)T.push_back(i);dfs(T,mask^(1<<j),mass/p);}
}
int main(){vector<U>f{0,1},c{1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);for(unsigned t=1;c.back()<=2*center;t++){assert(W(c.back())*(4*t-2)%(t+1)==0);c.push_back(W(c.back())*(4*t-2)/(t+1));}set<U> ss;for(unsigned s=2;s<f.size();s++)for(unsigned t=1;t<c.size();t++){U h=f[s]+c[t];if(h+3<=center&&h%2==0)ss.insert(h);}sh.assign(ss.begin(),ss.end());assert(sh.size()==815);cout<<"even shifts "<<sh.size()<<'\n';
 for(int p:ps){vector<uint8_t> v;for(U h:sh)v.push_back(h%p);rems.push_back(move(v));}r.resize(ps.size());vector<int>S;for(unsigned i=0;i<sh.size();i++)S.push_back(i);U total=1;for(int p:ps)total*=p;
 dfs(S,(1<<ps.size())-1,total);assert(pruned+leaves==total);cout<<"classes "<<solutions.size()<<" total "<<total<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<"\n";for(auto [n,k]:solutions)cout<<"class "<<n<<" "<<k<<"\n";for(unsigned i=0;i<visits.size();i++)cout<<"depthremaining "<<i<<" nodes "<<visits[i]<<" prune "<<prunes[i]<<"\n";}
