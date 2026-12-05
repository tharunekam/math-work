// Construct isomorphism classes of simple 2-(9,3,3) designs through Pasch trades.
// Canonicalization uses the cubic link graph of an individual point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using perm8=array<int,8>;using tr=array<int,3>;using Mask=__uint128_t;
tr triples[84];int tri[9][9][9],pair8[8][8];
struct Link{uint32_t best;vector<perm8> perm;};map<uint32_t,Link> links;
int choose(int a,int b,int c){tr t{a,b,c};sort(t.begin(),t.end());return tri[t[0]][t[1]][t[2]];}
Mask bit(int a){return Mask(1)<<a;}
const Link& link_class(uint32_t E){
 auto it=links.find(E);if(it!=links.end())return it->second;
 perm8 p{0,1,2,3,4,5,6,7}; vector<pair<uint32_t,perm8>> images;uint32_t best=~uint32_t(0);
 do{uint32_t target=0;for(int i=0;i<8;++i)for(int j=i+1;j<8;++j)if(E&(1u<<pair8[i][j]))target|=1u<<pair8[p[i]][p[j]];
   images.push_back({target,p});best=min(best,target);
 }while(next_permutation(p.begin(),p.end()));
 vector<perm8> transforms;for(auto& [img,f]:images)if(img==best)transforms.push_back(f);
 for(auto& [img,f]:images)if(!links.count(img)){
   auto& cls=links[img];cls.best=best;for(auto& g:transforms){perm8 h{};for(int i=0;i<8;++i)h[f[i]]=g[i];cls.perm.push_back(h);}
 }
 return links.at(E);
}
Mask canon(Mask B){
 vector<tr> set;for(int i=0;i<84;++i)if(B&bit(i))set.push_back(triples[i]);
 array<const Link*,9> local;uint32_t least=~uint32_t(0);
 for(int r=0;r<9;++r){uint32_t E=0;for(auto t:set){int u=-1,v=-1;bool hit=false;
   for(int p:t)if(p==r)hit=true;else if(u<0)u=p-(p>r);else v=p-(p>r);
   if(hit)E|=1u<<pair8[u][v];}local[r]=&link_class(E);least=min(least,local[r]->best);}
 Mask best=~Mask(0);
 for(int r=0;r<9;++r)if(local[r]->best==least) for(auto& p:local[r]->perm){
   array<int,9> f;for(int x=0;x<9;++x)f[x]=(x==r)?0:p[x-(x>r)]+1;
   Mask m=0;for(auto t:set)m|=bit(choose(f[t[0]],f[t[1]],f[t[2]]));best=min(best,m);
 }return best;
}
int main(){
 int n=0;for(int a=0;a<9;++a)for(int b=a+1;b<9;++b)for(int c=b+1;c<9;++c){triples[n]={a,b,c};tri[a][b][c]=n++;}
 n=0;for(int a=0;a<8;++a)for(int b=a+1;b<8;++b)pair8[a][b]=pair8[b][a]=n++;
 vector<pair<Mask,Mask>> trades;
 for(int bits=0;bits<512;++bits)if(__builtin_popcount((unsigned)bits)==6){vector<int> ps;for(int j=0;j<9;++j)if(bits&(1<<j))ps.push_back(j);
   do{if(!(ps[0]<ps[1]&&ps[2]<ps[3]&&ps[4]<ps[5]&&ps[0]<ps[2]&&ps[2]<ps[4]))continue;
    Mask first=0,second=0;for(int h=0;h<8;++h){int i=choose(ps[h&1],ps[2+((h>>1)&1)],ps[4+(h>>2)]);if(__builtin_parity((unsigned)h))first|=bit(i);else second|=bit(i);}trades.push_back({first,second});
   }while(next_permutation(ps.begin(),ps.end()));}
 map<Mask,int> ids; vector<Mask> queue;
 Mask initial=0;int a,b,c;while(cin>>a>>b>>c)initial|=bit(choose(a,b,c));initial=canon(initial);queue.push_back(initial);ids[initial]=0;
 for(size_t e=0;e<queue.size();++e){Mask m=queue[e];for(auto [x,y]:trades){if(((m&x)==x&&!(m&y))||((m&y)==y&&!(m&x))){Mask t=canon(m^x^y);if(!ids.count(t)){ids[t]=queue.size();queue.push_back(t);}}}}
 for(auto& [m,i]:ids){int cnt=0;for(n=0;n<84;++n)if(m&bit(n)){cout<<' '<<n;++cnt;}cout<<'\n';if(cnt!=36)return 1;}
 cerr<<"Pasch-connected simple designs: "<<queue.size()<<'\n';
}
