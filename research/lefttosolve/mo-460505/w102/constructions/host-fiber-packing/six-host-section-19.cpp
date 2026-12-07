#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/max_cardinality_matching.hpp>
using namespace std;
using B=__uint128_t;
using V=array<int,5>;
B bit(int i){return B(1)<<i;}
int pc(B x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int low(B x){assert(x);return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
vector<int> pts(B x){vector<int> r;while(x){r.push_back(low(x));x&=x-1;}return r;}
int code(V v){int r=0;for(int x:v)r=3*r+x;return r;}
int mod(int x){return (x%3+3)%3;}
V decode(int i){V v{};for(int j=4;j>=0;--j){v[j]=i%3;i/=3;}return v;}
V norm(V v){int c=0;for(int x:v)if(x){c=x;break;}assert(c);for(int& x:v)x=mod(x*c);return v;}
array<int,243> indexOf;vector<V> points;B pairMask[121][121];B full,Hfull,H;
array<V,4> D={V{1,0,0,0,0},V{0,1,0,0,0},V{0,0,1,0,0},V{1,1,1,0,0}};
int E[4][2]={{1,2},{0,2},{0,1},{0,1}};
B host(int g,array<int,4> m){V p{},q{};p[E[g][0]]=m[0];q[E[g][0]]=m[1];p[E[g][1]]=m[2];q[E[g][1]]=m[3];p[3]=q[4]=1;B r=0;
 for(int x=0;x<3;++x)for(int y=0;y<3;++y)for(int z=0;z<3;++z){if(!y&&!z)continue;V v{};for(int j=0;j<5;++j)v[j]=mod(x*D[g][j]+y*p[j]+z*q[j]);r|=bit(indexOf[code(norm(v))]);}assert(pc(r)==12);return r;}
struct State{B mask=0,forbid=0,verts=0;int edges=0;};
B occupied,freePts;vector<B> hosts;set<B> seen;long long branches=0,completed=0,sections=0,exceptional=0;map<pair<int,int>,long long> hist;map<int,int> maxbound,exact17;map<int,long long> counts;
bool add(State& s,int p){if((s.mask|s.forbid)&bit(p))return false;B a=s.mask;while(a){int q=low(a);a&=a-1;B t=pairMask[p][q];s.forbid|=t;if(!(t&occupied)){s.edges++;s.verts|=t;}}s.mask|=bit(p);return true;}
void test(State s){int n=pc(s.mask),m=min(s.edges,pc(s.verts)/2);sections++;counts[n]++;hist[{n,m}]++;maxbound[n]=max(maxbound[n],m);
 if(n==17&&m>=22){exceptional++;using Graph=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;Graph g(121);auto p=pts(s.mask);for(size_t i=0;i<p.size();++i)for(size_t j=0;j<i;++j){B t=pairMask[p[i]][p[j]];if(t&occupied)continue;int x=low(t),y=low(t&~bit(x));boost::add_edge(x,y,g);}vector<Graph::vertex_descriptor> mate(121);boost::edmonds_maximum_cardinality_matching(g,mate.data());int matching=boost::matching_size(g,mate.data());exact17[matching]++;}
}
void extra(State s,B avail){test(s);if(pc(s.mask)==19)return;avail&=~s.forbid;while(avail){int p=low(avail);avail&=avail-1;State t=s;assert(add(t,p));extra(t,avail);}}
void fill(State s){if(!seen.insert(s.mask).second)return;B block=s.mask|s.forbid;int best=-1,slack=999;array<int,5> count{};for(int i=0;i<5;++i){count[i]=pc(hosts[i]&s.mask);if(count[i]>3)return;if(count[i]==3)block|=hosts[i];}for(int i=0;i<5;++i)if(count[i]<3){int a=pc(hosts[i]&~block)-(3-count[i]);if(a<slack){slack=a;best=i;}}if(best<0){completed++;extra(s,freePts);return;}if(slack<0||pc(s.mask)>=19)return;B a=hosts[best]&~block;while(a){int p=low(a);a&=a-1;State t=s;assert(add(t,p));fill(t);}}
int main(){indexOf.fill(-1);for(int i=1;i<243;++i){V v=decode(i);if(norm(v)==v){indexOf[i]=points.size();points.push_back(v);}}assert(points.size()==121);full=(B(1)<<121)-1;Hfull=0;H=0;for(int i=0;i<121;++i){if(!points[i][3]&&!points[i][4])Hfull|=bit(i);for(auto d:D)if(points[i]==d)H|=bit(i);for(int j=0;j<i;++j){V a{},b{};for(int k=0;k<5;++k){a[k]=mod(points[i][k]+points[j][k]);b[k]=mod(points[i][k]-points[j][k]);}pairMask[i][j]=pairMask[j][i]=bit(indexOf[code(norm(a))])|bit(indexOf[code(norm(b))]);assert(pc(pairMask[i][j])==2);}}
 B a0=host(0,{0,0,0,0}),a1=host(0,{1,0,0,1});vector<pair<B,B>> C[3];occupied=0;
 for(int g=1;g<4;++g)for(int k=0;k<81;++k){int q=k;array<int,4> m;for(int& x:m){x=q%3;q/=3;}B h=host(g,m),i=h&a0,j=h&a1;if(pc(i)!=1||pc(j)!=1)continue;State s;bool ok=true;for(int p:pts(H|i|j))if(!add(s,p)){ok=false;break;}if(ok)C[g-1].push_back({h,i|j});}
 for(auto [a,s]:C[0])for(auto [b,t]:C[1])for(auto [c,u]:C[2]){B x=a&b,y=a&c,z=b&c;if(pc(x)!=1||pc(y)!=1||pc(z)!=1)continue;B forced=H|s|t|u|x|y|z;hosts={a0,a1,a,b,c};bool ok=true;occupied=Hfull;for(B h:hosts){if(pc(h&forced)>3)ok=false;occupied|=h;}if(!ok)continue;State st;for(int p:pts(forced))if(!add(st,p)){ok=false;break;}if(!ok)continue;branches++;seen.clear();freePts=full&~occupied;fill(st);}
 assert(branches==90&&completed==1638&&sections==4517226);cout<<"branches "<<branches<<" completed "<<completed<<" sections "<<sections<<"\n";for(auto [n,c]:counts)cout<<n<<" "<<c<<" "<<maxbound[n]<<"\n";cout<<"n17 exceptional "<<exceptional<<" exact matching histogram\n";for(auto [m,c]:exact17)cout<<m<<" "<<c<<"\n";}
