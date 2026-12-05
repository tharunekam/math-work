// Independent descending-complement census for the compulsory third vector host.
// Emit each surviving assignment sorted by physical projective direction.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
template<class T> vector<T> read(const char* path,int n){
 vector<T>x(n);ifstream f(path,ios::binary);f.read((char*)x.data(),n*sizeof(T));
 if(!f||f.peek()!=EOF)throw runtime_error(path);return x;
}
int main(int argc,char**argv){
 if(argc!=9)throw runtime_error("usage: verify-third-host signed.bin mask.bin flags.bin templates.bin first.tsv second.tsv axis total");
 auto T=read<int16_t>(argv[1],N);auto mask=read<uint8_t>(argv[2],(N*N+7)/8),flags=read<uint8_t>(argv[3],F*N),bank=read<uint8_t>(argv[4],3744*13);
 int d=stoi(argv[7]),s=stoi(argv[8]);
 vector<uint16_t>A(N*N);array<int,N>opp,rep;for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)A[N*x+y];};for(int x=0;x<N;x++){opp[x]=add(x,x);rep[x]=min(x,opp[x]);}
 auto sub=[&](int x,int y){return add(x,opp[y]);};
 const vector<int> local=[&](){vector<int>v;for(int i=1;i<27;i++)if(i==rep[i])v.push_back(i);return v;}();
 set<int> H[2];for(int i=0;i<2;i++){ifstream f(argv[5+i]);int a,b;while(f>>a>>b)H[i].insert(a);assert(H[i].size()==13);}
 vector<vector<int>>P(F);map<int,vector<pair<int,int>>> pairs;
 for(int i=0;i<F*N;i++)if(flags[i]==1)P[i/N].push_back(i%N);
 for(int f=0;f<F;f++)for(int x:P[f])for(int y:P[f])if(y<x)pairs[rep[sub(x,y)]].emplace_back(f,add(x,y));
 set<int>shorts;vector<array<int,4>>fixed;for(int x=1;x<N;x++)if(x==rep[x]&&T[x]>=0){
  int t=T[x];if(!t)shorts.insert(x);else fixed.push_back({x,rep[t],rep[add(x,t)],rep[sub(x,t)]});}
 vector<int>U;for(int x:{0,d,opp[d]})for(int y:{0,s,opp[s]})U.push_back(add(x,y));
 set<int>covered(U.begin(),U.end());assert(covered.size()==9);int target=0,spacecount=0,candidates=0;
 for(int w=N-1;w>0;w--)if(!covered.count(w)){
  vector<int>points;for(int z:{0,w,opp[w]})for(int y:{0,s,opp[s]})for(int x:{0,d,opp[d]})points.push_back(add(add(x,y),z));
  set<int>axes;vector<int>dirs;for(int j:local){axes.insert(rep[points[j]]);dirs.push_back(rep[points[j]]);}assert(axes.size()==13);
  for(int z:points)covered.insert(z);spacecount++;
  bool bad=false;
  for(auto&h:H){int count=0;for(int ax:axes)count+=h.count(ax);if(count>1&&count<13)bad=true;}
  for(auto L:fixed){int count=0;for(int ax:L)count+=axes.count(ax);if(count>0&&count<4)bad=true;}
  if(bad)continue;
  array<int,N>coset;coset.fill(-1);for(int u=N-1;u>=0;u--)if(coset[u]<0)for(int v:points)coset[add(u,v)]=u;
  map<int,int>req;for(auto&frag:P){map<int,vector<int>>b;for(int p:frag)b[coset[p]].push_back(p);
   for(auto&kv:b){auto&v=kv.second;if(v.size()>=4){bad=true;break;}if(v.size()==3){
    int t=add(v[0],add(v[1],v[2]));for(int x:v)for(int y:v)if(x<y){
     int ax=rep[sub(x,y)];if(req.count(ax)&&req[ax]!=t)bad=true;req[ax]=t;}}}if(bad)break;}
  if(bad)continue;
  for(int k=0;k<3744;k++){
   if(points[bank[13*k]]!=s)continue;
   vector<pair<int,int>>cells;set<int>allshort=shorts;bool ok=true;
   for(int i=0;i<13&&ok;i++){
    int ax=dirs[i],t=points[bank[k*13+i]],index=ax*N+t;
    ok=(T[ax]<0||T[ax]==t)&&(!(mask[index/8]&(1<<(index%8))))&&(!req.count(ax)||req[ax]==t);
    if(!ok)break;
    for(auto[f,sum]:pairs[ax])if(flags[N*f+sub(t,sum)]==2){ok=false;break;}
    if(!t)allshort.insert(ax);cells.emplace_back(ax,t);
   }
   if(!ok)continue;
   for(int x:allshort)for(int y:allshort)if(x<y&&(allshort.count(rep[add(x,y)])||allshort.count(rep[sub(x,y)])))ok=false;
   if(!ok)continue;
   sort(cells.begin(),cells.end());cout<<"model";for(auto[x,y]:cells)cout<<" "<<x<<" "<<y;cout<<"\n";candidates++;
  }
 }
 assert(spacecount==121&&covered.size()==N);cout<<"summary "<<spacecount<<" "<<candidates<<"\n";
}
