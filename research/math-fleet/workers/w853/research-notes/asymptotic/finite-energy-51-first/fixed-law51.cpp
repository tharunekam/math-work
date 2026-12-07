#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using std::vector;
using Int=std::int64_t;
using Wide=__int128_t;
constexpr Int U=10000000, R=Int(1)<<32;
Int floorq(Int x,Int y){assert(y>0);return x>=0?x/y:-((-x+y-1)/y);}
Int ceilq(Int x,Int y){return -floorq(-x,y);}
struct Anchor{
 int n,g;Int base;
 vector<int> group;
 vector<Int> w,muLo,muHi,origin;
};
Anchor read(){
 Anchor a;std::cin>>a.n>>a.g>>a.base;assert(a.n==51&&a.g>=2&&a.g<=12);
 a.group.resize(a.n);a.w.resize(a.n);
 for(auto&v:a.group){std::cin>>v;assert(v>=0&&v<a.g);}
 for(auto&v:a.w){std::cin>>v;assert(v>0&&v<=1000000);}
 a.muLo.resize(a.n*a.g);a.muHi.resize(a.n*a.g);a.origin.resize(a.n*a.g);
 for(int k=0;k<a.n*a.g;k++){std::cin>>a.muLo[k]>>a.muHi[k]>>a.origin[k];assert(a.muLo[k]>=0&&a.muHi[k]<=U&&a.muHi[k]-a.muLo[k]<=1&&a.origin[k]>0);}
 return a;
}
Int lower(const Anchor&a,const vector<int>&f){
 const int n=a.n,g=a.g;
 Int bound=a.base,colLo[51]{},colHi[51]{},masses[12]{},values[51];
 for(int i=0;i<n;i++){
  Int B[12]{},minimum[12],scaleLo[12]{},scaleHi[12]{};
  std::fill(minimum,minimum+g,std::numeric_limits<Int>::max());
  for(int j=0;j<n;j++){Int x=a.w[j]*f[std::abs(i-j)];int k=a.group[j];B[k]+=x;minimum[k]=std::min(minimum[k],x);values[j]=x;}
  for(int k=0;k<g;k++){
   int h=g*i+k;Int b=B[k],o=a.origin[h],dl=U*(b-o),lo=floorq(dl,o),hi=ceilq(dl,o);
   if(b<=0||U+std::min<Int>(0,lo)<=0)return std::numeric_limits<Int>::min()/4;
   Int top=std::max(std::abs(lo),std::abs(hi));assert(top<3000000000LL);
   Int log=lo-ceilq(top*top,2*(U+std::min<Int>(0,lo)));
   assert(std::abs(log)<100000000000LL);bound+=floorq(log*(log>=0?a.muLo[h]:a.muHi[h]),U);
   masses[k]+=a.muLo[h]*minimum[k]/b;
   scaleLo[k]=a.muLo[h]*R/b;scaleHi[k]=ceilq(a.muHi[h]*R,b);
  }
  for(int j=0;j<n;j++){int k=a.group[j];Int x=values[j];colLo[j]+=Int((Wide(scaleLo[k])*x)>>32);colHi[j]+=Int((Wide(scaleHi[k])*x+R-1)>>32);}
 }
 for(int j=0;j<n;j++){auto k=a.group[j];Int lo=U-colHi[j],hi=U-colLo[j],s=std::max(std::abs(lo),std::abs(hi));if(masses[k]<=0||lo< -masses[k])return std::numeric_limits<Int>::min()/4;
  assert(s<3000000000LL);bound-=ceilq(s*s,masses[k]);}
 return bound;
}
int main(){std::ios::sync_with_stdio(false);std::cin.tie(nullptr);int L,na;std::cin>>L>>na;assert(L>0&&na>0);
 vector<Anchor> anchors;for(int i=0;i<na;i++)anchors.push_back(read());
 std::string line;std::getline(std::cin,line);unsigned long long total=0,failed=0;Int least=std::numeric_limits<Int>::max();vector<int>f(51);vector<unsigned long long>counts(na);
 while(std::getline(std::cin,line)){if(line.empty())continue;for(int i=0;i<51;i++)f[i]=i;
  std::size_t pos=0;while(pos<line.size()&&line[pos]!=' '){auto c=line.find(':',pos),e=line.find(',',c);assert(c!=std::string::npos&&e!=std::string::npos);int d=std::stoi(line.substr(pos,c-pos)),j=std::stoi(line.substr(c+1,e-c-1));assert(d>0&&d<51&&j>0&&j<51);f[d]=j;pos=e+1;}
  int energy=0;std::uint64_t mask=0;for(int d=0;d<51;d++){energy+=(d-f[d])*(d-f[d]);mask|=std::uint64_t(1)<<f[d];}assert(energy==L&&mask==(std::uint64_t(1)<<51)-1);
  total++;bool ok=false;for(int a=0;a<na;a++){Int b=lower(anchors[a],f);if(Wide(256*51*51)*b>Wide(U)*L){counts[a]++;least=std::min(least,b);ok=true;break;}}
  if(!ok){failed++;if(failed<=12)std::cerr<<line<<"\n";}
 }
 std::cout<<total<<" "<<failed<<" "<<least;for(auto k:counts)std::cout<<" "<<k;std::cout<<"\n";return failed?3:0;
}
