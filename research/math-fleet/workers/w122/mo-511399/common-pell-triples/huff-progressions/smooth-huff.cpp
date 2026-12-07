#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

using Z=mpz_class;
using U=uint64_t;
using V=std::vector<int>;
struct Row { Z up,down,t,k; uint32_t left,right; };
U power(U a,U n,U P){U answer=1;while(n){if(n&1)answer=answer*a%P;a=a*a%P;n/=2;}return answer;}
std::vector<std::pair<int,int>> base;
std::map<Z,std::vector<Row>> classes;
void signs(size_t i,const Z& u,const Z& v,const Z& k,const Z& t){
 if(i==base.size()){if(u>=v)classes[k].push_back({u,v,t,k,0,0});return;}
 const auto [p,e]=base[i];Z a=1,b=1;
 for(int j=0;j<=e;j++){Z kk=(j%2?k*p:k);signs(i+1,u*a,v,kk,t*b);
  if(j)signs(i+1,u,v*a,kk,t*b);a*=p;if(j%2)b*=p;}
}
U residue(const Z& z,U P){return mpz_fdiv_ui(z.get_mpz_t(),P);}
Z gcd(const Z& a,const Z& b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
bool prime(U x){if(x<2)return false;for(U d=2;d*d<=x;d++)if(x%d==0)return false;return true;}
int main(int argc,char** argv){
 if(argc<3)return 1;const int threshold=std::stoi(argv[1]);
 for(int i=2;i<argc;i++){std::string s=argv[i];auto u=s.find('^');if(u==s.npos)return 2;int p=std::stoi(s.substr(0,u)),e=std::stoi(s.substr(u+1));if(!prime(p)||e<1||(!base.empty()&&p<=base.back().first))return 3;base.push_back({p,e});}
 signs(0,1,1,1,1);U P=1000000007;
 for(;;){bool ok=prime(P);for(const auto& [k,rows]:classes)for(const auto &r:rows)if(residue(r.up+r.down,P)==0||residue(r.t,P)==0)ok=false;if(ok)break;P+=2;}
 for(auto& [k,rows]:classes)for(auto& r:rows){
  U t=residue(r.t,P);r.left=t*power(residue(r.up+r.down,P),P-2,P)%P;
  r.right=residue(r.up-r.down,P)*power(t,P-2,P)%P;}
 U comparisons=0,ambiguous=0,found=0;
 for(const auto& [ka,aa]:classes)for(const auto& [kb,bb]:classes){
  if(aa.size()<size_t(threshold)||bb.size()<size_t(threshold))continue;
  if(aa.size()*bb.size()>=UINT32_MAX)return 4;
  std::vector<std::pair<uint32_t,uint32_t>> hits;hits.reserve(aa.size()*bb.size());
  for(size_t i=0;i<aa.size();i++)for(size_t j=0;j<bb.size();j++)if(bb[j].up>bb[j].down)
   hits.push_back({(U(aa[i].left)*bb[j].right)%P,uint32_t(i*bb.size()+j)});
  comparisons+=hits.size();std::sort(hits.begin(),hits.end());
  for(size_t i=0;i<hits.size();){size_t j=i+1;while(j<hits.size()&&hits[i].first==hits[j].first)j++;
   if(j-i>=size_t(threshold)){ambiguous++;std::map<std::pair<Z,Z>,std::vector<uint32_t>> exact;
    for(size_t t=i;t<j;t++){auto id=hits[t].second;const auto& a=aa[id/bb.size()];const auto& b=bb[id%bb.size()];Z n=a.t*(b.up-b.down),d=b.t*(a.up+a.down),g=gcd(n,d);exact[{n/g,d/g}].push_back(id);}
    for(const auto& [frac,ids]:exact){size_t m=0;for(auto id:ids)if(aa[id/bb.size()].up>aa[id/bb.size()].down)m++;
     if(m<size_t(threshold))continue;found++;std::cout<<ka<<' '<<kb<<' '<<frac.first<<' '<<frac.second<<' '<<m;
     for(auto id:ids){const auto&a=aa[id/bb.size()];const auto&b=bb[id%bb.size()];std::cout<<' '<<a.up<<'/'<<a.down<<'/'<<b.up<<'/'<<b.down;}std::cout<<'\n';}
   }i=j;}}
 std::cerr<<"P "<<P<<" classes "<<classes.size()<<" comparisons "<<comparisons<<" modularBuckets "<<ambiguous<<" exactSystems "<<found<<"\n";
}
