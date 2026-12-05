// Enumerate K10 one-factorizations by exact cover with two normalized factors.
// For each new isomorphism type, mark all images containing either normalized pair.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Perm=array<int,10>;
using Design=array<int,9>;
struct Pattern{int first,second;vector<vector<int>>cycles;set<Design>known;};
vector<Perm> partners;
vector<Mask> masks;
unordered_map<Mask,int> indexof;
array<vector<int>,45> containing;
int edgeID[10][10];
vector<Pattern> patterns;
vector<Design> representatives;
int matching(Mask mask){return indexof.at(mask);}
void matchings(Perm m,int used,Mask mask){
 if(used==1023){indexof[mask]=masks.size();partners.push_back(m);masks.push_back(mask);return;}
 int x=0;while ((used>>x)&1)++x;
 for(int y=x+1;y<10;y++)if(!((used>>y)&1)){
  m[x]=y;m[y]=x;
  matchings(m,used|(1<<x)|(1<<y),mask|(Mask(1)<<edgeID[x][y]));
 }
}
vector<vector<int>>cycles(int a,int b){
 vector<vector<int>> ret;int seen=0;
 for(int i=0;i<10;i++)if(!((seen>>i)&1)){
  vector<int> v;int x=i;
  do{v.push_back(x);seen|=1<<x;x=partners[v.size()%2?a:b][x];}while(x!=i);
  ret.push_back(v);
 }
 sort(ret.begin(),ret.end(),[](auto&a,auto&b){return a.size()<b.size();});
 return ret;
}
void mark(const Design& d){
 for(int a:d)for(int b:d)if(a!=b){
  auto c=cycles(a,b);Pattern& p=patterns[c.size()==1?0:1];
  Perm map{};
  function<void(int)> extend=[&](int k){
   if(k==(int)c.size()){
    Design z{};
    for(int t=0;t<9;t++){Mask mask=0;auto f=partners[d[t]];
     for(int i=0;i<10;i++)if(i<f[i])mask|=Mask(1)<<edgeID[map[i]][map[f[i]]];
     z[t]=matching(mask);}
    sort(z.begin(),z.end());p.known.insert(z);return;
   }
   auto& target=p.cycles[k];int n=target.size();
   for(int shift=0;shift<n;shift++){int step=shift%2?-1:1;
    for(int j=0;j<n;j++)map[c[k][j]]=target[(shift+step*j+n)%n];
    extend(k+1);
   }
  };
  extend(0);
 }
}
void complete(int flag,Mask used,Design& d,int n){
 if(n==9){Design s=d;sort(s.begin(),s.end());if(!patterns[flag].known.count(s)){
  representatives.push_back(s);mark(s);}return;}
 Mask remaining=((Mask(1)<<45)-1)^used;
 // Branch on the first uncovered edge. A unique factor covers that edge in each completion.
 int e=__builtin_ctzll(remaining);
 for(int f:containing[e])if(!(masks[f]&used)){d[n]=f;complete(flag,used|masks[f],d,n+1);}
}
int main(){
 int e=0;for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)edgeID[a][b]=edgeID[b][a]=e++;
 matchings({},0,0);if(masks.size()!=945)return 2;
 for(int i=0;i<945;i++)for(int j=0;j<45;j++)if(masks[i]&(Mask(1)<<j))containing[j].push_back(i);
 for(int count=1;count<=2;count++){bool found=false;
  for(int b=1;b<945 && !found;b++)if(!(masks[0]&masks[b])){
   auto c=cycles(0,b);if((int)c.size()==count){patterns.push_back({0,b,c,{}});found=true;}
  }
 }
 for(int flag=0;flag<2;flag++){auto& p=patterns[flag];Design d{};d[0]=p.first;d[1]=p.second;
  complete(flag,masks[p.first]|masks[p.second],d,2);}
 cerr<<"representatives "<<representatives.size()<<" normalized labelled completions "
     <<patterns[0].known.size()<<" "<<patterns[1].known.size()<<"\n";
 if(representatives.size()!=396)return 3;
 for(const auto& d:representatives){bool first=true;for(int i:d){if(!first)cout<<" ";first=false;
  for(int x=0;x<10;x++)if(x<partners[i][x])cout<<x<<partners[i][x];}cout<<"\n";}
}
