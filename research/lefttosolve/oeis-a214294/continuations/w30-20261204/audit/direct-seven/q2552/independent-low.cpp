#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using U=uint32_t;using K=uint64_t;
struct Sig{U east,south;K shared;auto operator<=>(const Sig&)const=default;};
struct Tile{std::array<int,5> points;U east=0,south=0;K shared=0;std::vector<int> conflict;};
struct Search{
 std::vector<Tile> tiles;std::array<std::vector<int>,361> incident;std::array<int,361> count{},covered{},wanted{};
 std::vector<int> bad;std::set<Sig>& out;K visited=0,leaves=0;
 explicit Search(U h,U k,std::set<Sig>& result):out(result){
  for(int r=0;r<17;r++)for(int c=0;c<17;c++)wanted[19*r+c]=1;
  std::array<int,2> holes={int(19*(h/16)+h%16),int(19*(k/16)+k%16)};
  for(int p:holes)wanted[p]=0;
  for(int r=0;r<17;r++)for(int c=0;c<17;c++)for(int a:{0,2})for(int b:{0,2}){
   Tile t;int n=0;bool in=false,opposite=false,hit=false;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i==a||j==b){
     int rr=r+i,cc=c+j,p=19*rr+cc;t.points[n++]=p;hit|=(p==holes[0]||p==holes[1]);in|=(rr<=16&&cc<=16);opposite|=(rr>=16&&cc>=16);
     if(rr<16&&cc>=17)t.east|=1u<<(2*rr+cc-17);
     if(cc<16&&rr>=17)t.south|=1u<<(2*cc+rr-17);
   }
   if(hit||!in)continue;
   if(opposite){assert(r>=14&&c>=14);t.shared=K(1)<<(4*((r-14)*3+c-14)+2*(a==2)+(b==2));}
   int id=tiles.size();tiles.push_back(t);for(int p:t.points){incident[p].push_back(id);count[p]++;}
  }bad.resize(tiles.size());
  for(auto& t:tiles){for(int p:t.points)t.conflict.insert(t.conflict.end(),incident[p].begin(),incident[p].end());
   std::sort(t.conflict.begin(),t.conflict.end());t.conflict.erase(std::unique(t.conflict.begin(),t.conflict.end()),t.conflict.end());}
 }
 void visit(U E,U S,K J){visited++;int best=-1,degree=100;
  for(int r=0;r<17;r++)for(int c=0;c<17;c++){int p=19*r+c;if(wanted[p]&&!covered[p]&&count[p]<degree){best=p;degree=count[p];if(!degree)return;}}
  if(best<0){out.insert({E,S,J});leaves++;return;}
  for(int id:incident[best])if(!bad[id]){auto &t=tiles[id];for(int p:t.points)covered[p]++;
   for(int q:t.conflict)if(!bad[q]++)for(int p:tiles[q].points)count[p]--;
   visit(E|t.east,S|t.south,J|t.shared);
   for(int q:t.conflict)if(!--bad[q])for(int p:tiles[q].points)count[p]++;
   for(int p:t.points)covered[p]--;
  }
 }
};
K rotate(K j){K n=0;for(int k=0;k<36;k++)n=2*n+((j>>k)&1);return n;}
std::array<U,2> shared(K j){
 std::array<U,2> o{};for(int r=14;r<=16;r++)for(int c=14;c<=16;c++)for(int a:{0,2})for(int b:{0,2}){
  int k=4*((r-14)*3+c-14)+a+b/2;if(!((j>>k)&1))continue;
  for(int i=0;i<3;i++)for(int l=0;l<3;l++)if(i==a||l==b){int R=r+i,C=c+l;
   if(R<16&&C>16)o[0]|=1u<<(2*(R-14)+C-17);
   if(R>16&&C<16)o[1]|=1u<<(2*((32-R)-14)+(32-C)-17);
  }
 }return o;
}
std::array<U,2> high(U E,U S){
 U common=0,total=0;
 for(int r=0;r<16;r++)for(int c=0;c<16;c++)if(r>=14||c>=14){
  bool east=(c>=14)&&((E>>(2*r+15-c))&1),south=(r>=14)&&((S>>(2*c+15-r))&1);
  if(east||south)total++;if(east&&south)common|=1u<<(2*(r-14)+15-c);
 }return {common,total};
}
int main(){
 std::set<Sig> out;for(auto [h,k]:std::vector<std::pair<U,U>>{{0,2},{0,32},{3,50},{35,48}}){Search s(h,k,out);s.visit(0,0,0);std::cerr<<"PIVOT "<<h<<" "<<k<<" nodes "<<s.visited<<" leaves "<<s.leaves<<" cumulative "<<out.size()<<"\n";}
 std::ofstream z("low-relations");std::map<K,std::vector<Sig>> bin;for(auto a:out){z<<a.east<<" "<<a.south<<" "<<a.shared<<"\n";bin[a.shared].push_back(a);}z.close();
 std::set<std::pair<K,K>> needs;K matched=0,pass=0,area=0;
 for(auto &[j,as]:bin){auto it=bin.find(rotate(j));if(it==bin.end())continue;auto wants=shared(j);
  for(auto a:as)for(auto b:it->second){matched++;auto ne=high(a.east,b.south),sw=high(b.east,a.south);
   if(ne[0]!=wants[0]||sw[0]!=wants[1])continue;pass++;
   if((256-5-ne[1])%5||(256-5-sw[1])%5)continue;area++;
   K p=K(a.east)<<32|b.south,q=K(b.east)<<32|a.south;
   needs.emplace(std::min(p,q),std::max(p,q));
  }
 }
 std::ofstream data("needed",std::ios::binary);for(auto [p,q]:needs){data.write((char*)&p,8);data.write((char*)&q,8);}data.close();
 std::cerr<<"PAIRS "<<matched<<" "<<pass<<" "<<area<<" "<<needs.size()<<"\n";std::system("sha256sum low-relations needed");
}
