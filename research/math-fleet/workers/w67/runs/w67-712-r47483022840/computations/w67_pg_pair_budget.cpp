#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=array<int,3>; using B=bitset<234>;
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
vector<B> masks; uint64_t nodes=0; vector<int> path,witness;
// Each later addition costs at least its overlap with the current union.
// The sum of the smallest 'left' such costs is a lower bound.
bool dfs(int first,int left,int slack,const B& covered){
 ++nodes; if(!left){witness=path;return true;}
 vector<pair<int,int>> viable; int hist[19]={};
 for(int i=first;i<(int)masks.size();++i){int c=(covered&masks[i]).count();if(c<=slack){viable.push_back({i,c});++hist[c];}}
 if((int)viable.size()<left)return false;
 int budget=slack, need=left;for(int c=0;c<=18&&need;c++){int n=min(need,hist[c]);budget-=n*c;need-=n;}if(budget<0)return false;
 for(int j=0;j+left<=(int)viable.size();++j){auto [i,c]=viable[j];path.push_back(i);if(dfs(i+1,left-1,slack-c,covered|masks[i]))return true;path.pop_back();}
 return false;
}
int main(int argc,char**argv){vector<V> pts;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);
 vector<int> caps;for(int a=0;a<13;++a)for(int b=a+1;b<13;++b)for(int c=b+1;c<13;++c)for(int d=c+1;d<13;++d)if(det(pts[a],pts[b],pts[c])%3&&det(pts[a],pts[b],pts[d])%3&&det(pts[a],pts[c],pts[d])%3&&det(pts[b],pts[c],pts[d])%3)caps.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));assert(caps.size()==234);
 for(int a=0;a<13;++a)for(int b=a+1;b<13;++b){B m;int p=(1<<a)|(1<<b);for(int i=0;i<234;++i)if((caps[i]&p)==p)m.set(i);assert(m.count()==18);masks.push_back(m);}assert(masks.size()==78);
 // PGL(3,3) acts transitively on distinct unordered pairs: lift the
 // two points to independent vectors, extend to a basis, and map bases.
 // Thus some selected pair may be moved to index 0; this is then first.
 assert(argc==3);int p=stoi(argv[1]),s=stoi(argv[2]);path={0};bool ok=dfs(1,p-1,s,masks[0]);cout<<"pairs="<<p<<" overlap_budget="<<s<<" feasible="<<ok<<" nodes="<<nodes<<" witness=";for(int i:witness)cout<<i<<',';cout<<endl;
}
