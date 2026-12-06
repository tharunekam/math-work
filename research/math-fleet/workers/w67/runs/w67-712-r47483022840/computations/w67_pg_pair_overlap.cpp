#include <array>
#include <cassert>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,3>; using B=bitset<234>;
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
vector<B> masks; uint64_t nodes=0; int best=0; vector<int> path,witness;
// Exhaustively search increasing pair indices. Overlap is sum of individual
// incidences minus union size; it never decreases when another pair is added.
bool dfs(int first,int left,int slack,B covered){
 ++nodes; if((int)path.size()>best){best=path.size();witness=path;}
 if(!left)return true;
 vector<int> viable; for(int i=first;i<(int)masks.size();++i)if((int)(covered&masks[i]).count()<=slack)viable.push_back(i);
 if((int)viable.size()<left)return false;
 for(int j=0;j+left<=(int)viable.size();++j){int i=viable[j];path.push_back(i);if(dfs(i+1,left-1,slack-(covered&masks[i]).count(),covered|masks[i]))return true;path.pop_back();}
 return false;
}
int main(){vector<V> pts;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);
 vector<int> caps;for(int a=0;a<13;++a)for(int b=a+1;b<13;++b)for(int c=b+1;c<13;++c)for(int d=c+1;d<13;++d)if(det(pts[a],pts[b],pts[c])%3&&det(pts[a],pts[b],pts[d])%3&&det(pts[a],pts[c],pts[d])%3&&det(pts[b],pts[c],pts[d])%3)caps.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));assert(caps.size()==234);
 for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){B m;int p=(1<<a)|(1<<b);for(int i=0;i<234;++i)if((caps[i]&p)==p)m.set(i);assert(m.count()==18);masks.push_back(m);}assert(masks.size()==78);
 // At d=7, total<=69 implies e+p<=24. For e=14, pad the
 // link to p=10. Each extra covers at most four caps; 178 caps
 // must be covered by those ten pairs, i.e. overlap <=2.
 for(auto [p,s]:vector<pair<int,int>>{{10,2}}){nodes=0;best=0;path.clear();witness.clear();bool ok=dfs(0,p,s,B{});cout<<"pairs="<<p<<" overlap_budget="<<s<<" feasible="<<ok<<" nodes="<<nodes<<" deepest_visited="<<best<<" path=";for(int i:witness)cout<<i<<',';cout<<endl;}
}
