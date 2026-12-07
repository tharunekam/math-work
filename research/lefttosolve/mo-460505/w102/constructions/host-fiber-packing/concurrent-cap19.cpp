#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/max_cardinality_matching.hpp>
using namespace std;using U=uint32_t;using B=__uint128_t;using V=array<int,5>;using A=array<int,3>;
int mod(int x){return (x%3+3)%3;}int pc(U x){return __builtin_popcount(x);}int pc(B x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}int low(B x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
B bit(int p){return B(1)<<p;}U b(int p){return U(1)<<p;}vector<int> pts(B x){vector<int> a;while(x){a.push_back(low(x));x&=x-1;}return a;}
int code(V a){int r=0;for(int x:a)r=3*r+x;return r;}int code(A a){return 9*a[0]+3*a[1]+a[2];}V decode(int i){V v{};for(int j=4;j>=0;j--){v[j]=i%3;i/=3;}return v;}V norm(V v){int c=0;for(int x:v)if(x){c=x;break;}assert(c);for(int &x:v)x=mod(x*c);return v;}
array<int,243> ix;vector<V> P;B pairMask[121][121];B hostFull,frame;B lift[4][27];int plus_[27][27],minus_[27][27],neg[27];U forbidden[27];vector<U> by[7],rep[7];vector<B> graphs;map<int,long long> matchingHist;long long tested=0,caps=0,rosters=0,capWithRoster=0,matchingTests=0,perfect=0,normalizedPairs=0;int maxMatching=0;
array<array<int,2>,4> Q={array<int,2>{1,0},{0,1},{1,1},{1,2}};
void capgen(U mask,U avail){int n=pc(mask);assert(n<=6);by[n].push_back(mask);while(avail){int p=__builtin_ctz(avail);avail&=avail-1;bool ok=true;U x=mask;while(x){int q=__builtin_ctz(x);x&=x-1;if(mask&b(neg[plus_[p][q]])){ok=false;break;}}if(ok)capgen(mask|b(p),avail&~forbidden[p]);}}
U translate(U mask,int p){U r=0;while(mask){int q=__builtin_ctz(mask);mask&=mask-1;r|=b(plus_[p][q]);}return r;}
U sumset(U a,U c,bool subtract=false){U r=0;while(a){int p=__builtin_ctz(a);a&=a-1;U x=c;while(x){int q=__builtin_ctz(x);x&=x-1;r|=b(subtract?minus_[p][q]:plus_[p][q]);}}return r;}
U negate_set(U x){U r=0;while(x){int p=__builtin_ctz(x);x&=x-1;r|=b(neg[p]);}return r;}
B physical(U mask,int q){B r=0;while(mask){int p=__builtin_ctz(mask);mask&=mask-1;r|=lift[q][p];}return r;}
void match(B cap,B occupied){matchingTests++;using Graph=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;Graph g(121);auto p=pts(cap);int edges=0;B incident=0;for(size_t i=0;i<p.size();i++)for(size_t j=0;j<i;j++){B t=pairMask[p[i]][p[j]];if(t&occupied)continue;assert(!(t&cap));int x=low(t),y=low(t&~bit(x));boost::add_edge(x,y,g);edges++;incident|=t;}
 if(edges<24||pc(incident)<48){matchingHist[-1]++;return;}vector<Graph::vertex_descriptor> mate(121);boost::edmonds_maximum_cardinality_matching(g,mate.data());int m=boost::matching_size(g,mate.data());matchingHist[m]++;maxMatching=max(maxMatching,m);if(m==24)perfect++;
}
void test(U a,U b0,U c,U d){caps++;B cap=frame|physical(a,0)|physical(b0,1)|physical(c,2)|physical(d,3);assert(pc(cap)==19);B outside=cap&~hostFull;vector<B> candidates;for(B h:graphs)if(pc(h&outside)==3)candidates.push_back(h);if(candidates.size()<5)return;long long before=rosters;
 auto dfs=[&](auto&& self,size_t i,int depth,B occupied,B covered)->void{if(depth==5){assert(covered==outside);rosters++;match(cap,occupied);return;}if(candidates.size()-i<(size_t)(5-depth))return;for(size_t j=i;j<candidates.size();j++){B h=candidates[j];if(!(occupied&h))self(self,j+1,depth+1,occupied|h,covered|(h&outside));}};
 dfs(dfs,0,0,hostFull,0);if(rosters>before)capWithRoster++;
}
int main(){ix.fill(-1);for(int i=1;i<243;i++){V v=decode(i);if(v==norm(v)){ix[i]=P.size();P.push_back(v);}}assert(P.size()==121);array<V,4>D={V{1,0,0,0,0},V{0,1,0,0,0},V{0,0,1,0,0},V{1,1,1,0,0}};for(int i=0;i<121;i++){if(P[i][3]==0&&P[i][4]==0)hostFull|=bit(i);for(auto v:D)if(P[i]==v)frame|=bit(i);for(int j=0;j<i;j++){V a{},b{};for(int k=0;k<5;k++){a[k]=mod(P[i][k]+P[j][k]);b[k]=mod(P[i][k]-P[j][k]);}pairMask[i][j]=pairMask[j][i]=bit(ix[code(norm(a))])|bit(ix[code(norm(b))]);}}
 for(int p=0;p<27;p++){A x={p/9,p/3%3,p%3};neg[p]=code(A{mod(-x[0]),mod(-x[1]),mod(-x[2])});for(int q=0;q<27;q++){A y={q/9,q/3%3,q%3},a{},b0{};for(int k=0;k<3;k++){a[k]=mod(x[k]+y[k]);b0[k]=mod(x[k]-y[k]);}plus_[p][q]=code(a);minus_[p][q]=code(b0);for(auto v:D)if(q!=p&&((b0[0]==v[0]&&b0[1]==v[1]&&b0[2]==v[2])||(b0[0]==2*v[0]&&b0[1]==2*v[1]&&b0[2]==2*v[2])))forbidden[p]|=b(q);}for(int q=0;q<4;q++)lift[q][p]=bit(ix[code(norm(V{x[0],x[1],x[2],Q[q][0],Q[q][1]}))]);}
 capgen(0,(U(1)<<27)-1);int want[7]={1,27,243,864,1080,162,27};for(int n=0;n<7;n++){assert(by[n].size()==(size_t)want[n]);for(U a:by[n]){bool ok=true;for(int p=0;p<27;p++)if(translate(a,p)<a){ok=false;break;}if(ok)rep[n].push_back(a);}}
 for(int k=0;k<81;k++){int a=k%3,b0=k/3%3,c=k/9%3,d=k/27;B h=0;for(int q=0;q<4;q++){int x=Q[q][0],y=Q[q][1];for(int t=0;t<3;t++)h|=lift[q][code(A{t,mod(a*x+b0*y),mod(c*x+d*y)})];}assert(pc(h)==12);graphs.push_back(h);}
 for(int sa=4;sa<=5;sa++)for(int sb=4;sb<=sa;sb++)for(U a:rep[sa])for(U b0:rep[sb]){normalizedPairs++;U fc=sumset(a,b0),fd=sumset(a,b0,true);for(int sc=0;sc<=sb;sc++){int sd=15-sa-sb-sc;if(sd<0||sd>sb)continue;for(U c:by[sc])if(!(c&fc)){U f=negate_set(sumset(a,c))|sumset(b0,c)|fd;for(U d:by[sd])if(!(d&fd)){tested++;if(!(d&f))test(a,b0,c,d);}}}}
 cout<<"pairs "<<normalizedPairs<<" tests "<<tested<<" caps "<<caps<<" caps with roster "<<capWithRoster<<" rosters "<<rosters<<" matching tests "<<matchingTests<<" perfect "<<perfect<<" max exact "<<maxMatching<<"\n";for(auto [m,n]:matchingHist)cout<<m<<" "<<n<<"\n";
}
