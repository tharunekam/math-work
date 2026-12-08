#include <bits/stdc++.h>
using namespace std;
constexpr int S=198,M=2047;
struct T {int n,x,y,w,h;};
using W=vector<T>;
using Key=array<int,8>;
bool cross(T a,T b){return a.x<b.x+b.w&&b.x<a.x+a.w&&a.y<b.y+b.h&&b.y<a.y+a.h;}
bool compatible(const W&a,const W&b){for(T x:a)for(T y:b)if(cross(x,y))return false;return true;}
int main(){
 vector<int>B,I;ifstream seed("seed.txt");T t;while(seed>>t.n>>t.x>>t.y>>t.w>>t.h){if(t.x==0||t.x+t.w==S||t.y==0||t.y+t.h==S)B.push_back(t.n);else I.push_back(t.n);}
 sort(B.begin(),B.end());sort(I.begin(),I.end());set<int>C{40,43,47,51};map<Key,pair<int,int>> expected;ifstream in("domains.txt");Key k;int ct,idx=0;while(in>>k[0]>>k[1]>>k[2]>>k[3]>>k[4]>>k[5]>>k[6]>>k[7]>>ct){assert(expected.emplace(k,make_pair(idx++,ct)).second);}int impossible=0,arith=0,sets=0,rows=0;long long partitions=0,total=0;
 for(int n:B)if(!C.count(n))for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){
  int a1=I[i],a2=I[j];vector<int>b;for(int x:B)if(x!=n)b.push_back(x);b.push_back(a1);b.push_back(a2);sort(b.begin(),b.end());array<int,4>c{40,43,47,51};
  int need=4*S-accumulate(b.begin(),b.end(),0)-accumulate(c.begin(),c.end(),0)-4;if(need<0||need>11){impossible++;continue;}arith++;
  vector<int>e;for(int x:b)if(find(c.begin(),c.end(),x)==c.end())e.push_back(x);assert(e.size()==11);
  // Independent direct subset enumeration, without the original recurrence.
  int sum[M+1]{},pop[M+1]{};vector<int>possible[S+1];for(int mask=0;mask<=M;mask++){for(int p=0;p<11;p++)if(mask>>p&1){sum[mask]+=e[p];pop[mask]++;}for(int s=sum[mask];s<=sum[mask]+pop[mask]&&s<=S;s++)possible[s].push_back(mask);}
  bool any=false;
  do{if(c[1]>c[3])continue;for(int r=0;r<16;r++){
   W corners;for(int h=0;h<4;h++){int w=c[h]+((r>>h)&1),z=2*c[h]+1-w;corners.push_back({c[h],h==1||h==2?S-w:0,h>=2?S-z:0,w,z});}
   int g[4];for(int s=0;s<4;s++)g[s]=S-(s%2?corners[s].h+corners[(s+1)%4].h:corners[s].w+corners[(s+1)%4].w);
   // Opposite-side mask counts using direct complement lookup, not pair Counter joins.
   long long pcount=0;for(int a:possible[g[0]])for(int d:possible[g[1]])if(!(a&d))for(int f:possible[g[2]])if(!((a|d)&f)){int h=M^(a|d|f);if(sum[h]<=g[3]&&g[3]<=sum[h]+pop[h])pcount++;}
   Key key{c[0],c[1],c[2],c[3],r,n,a1,a2};if(!pcount){assert(!expected.count(key));continue;}any=true;rows++;partitions+=pcount;auto it=expected.find(key);assert(it!=expected.end()&&pcount==it->second.second);
   if(it->second.first<3342 || it->second.first>=11791)continue;
   // Build legal ordered words for each side independently by permutations and
   // choice of exactly the requisite long-side labels. Join on disjoint masks.
   array<map<int,vector<W>>,4> words;
   for(int s=0;s<4;s++)for(int mask:possible[g[s]]){
    vector<int>ids;for(int p=0;p<11;p++)if(mask>>p&1)ids.push_back(p);int delta=g[s]-sum[mask];
    for(int longs=mask;;longs=(longs-1)&mask){if(__builtin_popcount((unsigned)longs)==delta){
     do{W v;int at=s%2?corners[s].h:corners[s].w;for(int p:ids){int d=e[p]+((longs>>p)&1),z=2*e[p]+1-d;T t{e[p],0,0,d,z};if(s==0)t={e[p],at,0,d,z};if(s==1)t={e[p],S-z,at,z,d};if(s==2)t={e[p],S-at-d,S-z,d,z};if(s==3)t={e[p],0,S-at-d,z,d};v.push_back(t);at+=d;}
      if(compatible(v,corners))words[s][mask].push_back(move(v));
     }while(next_permutation(ids.begin(),ids.end()));
    }if(!longs)break;}
   }
   long long frames=0;
   for(auto &[a,va]:words[0])for(auto &[d,vd]:words[1])if(!(a&d))for(auto &[f,vf]:words[2])if(!((a|d)&f)){
    auto h=words[3].find(M^(a|d|f));if(h==words[3].end())continue;
    for(auto &x:va)for(auto&y:vd)if(compatible(x,y))for(auto&z:vf)if(compatible(y,z)&&compatible(x,z))for(auto &w:h->second)if(compatible(z,w)&&compatible(x,w)&&compatible(y,w))frames++;
   }
   total+=frames;cout<<it->second.first<<" "<<frames<<" "<<pcount<<"\n";
  }}while(next_permutation(c.begin()+1,c.end()));sets+=any;
 }
 assert(rows==(int)expected.size());cerr<<"impossible="<<impossible<<" arithmetic="<<arith<<" feasible="<<sets<<" rows="<<rows<<" partitions="<<partitions<<" frames="<<total<<"\n";
}
