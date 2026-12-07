#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
using Matching=std::array<int,7>;
using Perm=std::array<int,14>;
using Bag=std::unordered_map<int,U>;
constexpr int all=(1<<28)-1;
Matching image(Matching v,const Perm& h){
 for(int &p:v){int x=h[p/14],y=h[p%14];p=14*std::min(x,y)+std::max(x,y);}
 std::sort(v.begin(),v.end());return v;
}
U weight(const Bag& d,int k){auto it=d.find(k);return it==d.end()?0:it->second;}
U covers(const std::array<Bag,5>& sizes){
 const auto&a=sizes[1],&b=sizes[2],&c=sizes[3],&d=sizes[4];
 Bag pairs;
 for(auto it=a.begin();it!=a.end();it++)for(auto jt=a.begin();jt!=it;jt++){
  if(!(it->first & jt->first))pairs[it->first|jt->first]+=it->second*jt->second;
 }
 U fours=0,pairsAndDouble=0,doubles=0,oneAndTriple=0;
 for(auto [s,n]:pairs){fours+=n*weight(pairs,all^s);pairsAndDouble+=n*weight(b,all^s);}
 for(auto [s,n]:b)doubles+=n*weight(b,all^s);
 for(auto [s,n]:a)oneAndTriple+=n*weight(c,all^s);
 if(fours%6||doubles%2)throw std::runtime_error("invalid pairing multiplicity");
 return fours/6+pairsAndDouble+doubles/2+oneAndTriple+weight(d,all);
}
int main(){
 int n,k;std::cin>>n>>k;if(n!=17280||k!=96)return 2;
 Perm g{};for(int i=0;i<13;i++)g[i]=(3*i)%13;g[13]=13;
 std::vector<Matching> match(n);std::vector<int> shape(n);
 std::map<Matching,int> index;
 for(int i=0;i<n;i++){
  std::cin>>shape[i];for(int &q:match[i])std::cin>>q;
  if(std::popcount(static_cast<unsigned>(shape[i]))!=7)throw std::runtime_error("signature size");
  Matching a=match[i];for(int j=0;j<3;j++){
   if(!index.emplace(a,i).second)throw std::runtime_error("repeated perfect matching");a=image(a,g);
  }
 }
 U central=0,normal=0;
 for(int t=0;t<k;t++){
  int e;Perm h;std::cin>>e;for(int &x:h)std::cin>>x;
  std::vector<int> next(n);for(int i=0;i<n;i++)next[i]=index.at(image(match[i],h));
  std::array<Bag,5> sizes;std::vector<unsigned char> done(n);
  for(int i=0;i<n;i++)if(!done[i]){
   int j=i,len=0,mask=0;bool disjoint=true;
   do{if(done[j])throw std::runtime_error("nonpermutation");done[j]=1;len++;
      if(mask&shape[j])disjoint=false;mask|=shape[j];j=next[j];}while(j!=i);
   if(len<=4&&disjoint)sizes[len][mask]++;
  }
  U fixed=covers(sizes);normal+=fixed;if(e==1)central+=fixed;
  std::cout<<t<<" "<<e<<" "<<fixed<<"\n";
 }
 if(central%48||normal%96)throw std::runtime_error("nonintegral Burnside count");
 std::cout<<"orbits "<<central/48<<" "<<normal/96<<"\n";
}
