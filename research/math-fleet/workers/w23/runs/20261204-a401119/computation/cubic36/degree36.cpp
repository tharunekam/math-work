#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using W=std::uint64_t;
const W q=W(1)<<36, mod=q|119, N=q-1;
W mul(W a,W b){W r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=mod;}return r;}
W pw(W a,W e){W r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
using LUT=std::array<std::array<W,256>,5>;
LUT ft(int k){LUT t{};for(int j=0;j<36;j++){W a=W(1)<<j;for(int i=0;i<k;i++)a=mul(a,a);t[j/8][1<<(j%8)]=a;}
 for(auto &row:t)for(unsigned i=1;i<256;i++)if(i&(i-1))row[i]=row[i&(i-1)]^row[i&-i];return t;}
W ff(const LUT&t,W x){W r=0;for(auto &z:t){r^=z[x&255];x>>=8;}return r;}
int main(){
 if(pw(2,N)!=1)throw std::runtime_error("order");
 for(W p:{3,5,7,13,19,37,73,109})if(pw(2,N/p)==1)throw std::runtime_error("primitive");
 W gen=pw(2,(W(1)<<18)+1);std::array<W,18> bs{};bs[0]=1;
 for(int j=1;j<18;j++)bs[j]=mul(bs[j-1],gen);
 std::vector<W> base(1<<18);
 for(unsigned i=1;i<base.size();i++)base[i]=base[i&(i-1)]^bs[__builtin_ctz(i)];
 const LUT H=ft(18); const W t=mul(2,pw(2^ff(H,2),N-1));
 if((t^ff(H,t))!=1)throw std::runtime_error("absolute conjugation");
 for(auto ab:std::vector<std::pair<int,int>>{{3,9},{3,18},{3,21},{3,30},{6,15},{6,27},{9,18}}){
  auto [a,b]=ab;W d=1+(W(1)<<a)+(W(1)<<b);
  auto A=ft(a),B=ft(b);
  auto D=[&](W x){W y=ff(A,x),z=ff(B,x);return 1^x^y^z^mul(x,y)^mul(x^y,z);};
  auto full=[&](W x){return pw(x^1,d)^pw(x,d);};
  struct Hit{W x[2]{};int used=0;};std::unordered_map<W,Hit> tab;tab.reserve(1<<17);
  std::vector<W> pts;W target=0;const char* method="none";int tries=0;
  for(W x:base){if(x&1)continue;auto y=D(x);auto &z=tab[y];if(z.used==2){pts={x,x^1,z.x[0],z.x[0]^1,z.x[1],z.x[1]^1};target=y;method="subfield18";break;}z.x[z.used++]=x;}
  if(pts.empty() && ((a==3&&b==18)||(a==3&&b==21))){
   for(unsigned ti=1;ti<base.size()&&pts.empty();ti++){W x0=mul(t,base[ti]),y=D(x0);W mat[36]{},ref[36]{};std::vector<W> ker;
    for(int j=0;j<18;j++){W r=D(x0^bs[j])^y,mask=W(1)<<j;
     for(int i=35;i>=0;i--)if(r>>i&1){if(mat[i]){r^=mat[i];mask^=ref[i];}else{mat[i]=r;ref[i]=mask;break;}}
     if(!r)ker.push_back(mask);
    }
    if(ker.size()>=3){for(unsigned k=0;k<6;k++){W v=0;for(unsigned j=0;j<3;j++)if(k>>j&1)v^=ker[j];pts.push_back(x0^base[v]);}
     target=y;tries=ti;method="fixed_trace_linear_kernel";}
   }
  }
  for(unsigned ui=2;pts.empty()&&ui<2050;ui++){tries++;W u=base[ui],x0=mul(t,u);W mat[36]{},ref[36]{};std::vector<W> kern;
   for(int j=0;j<18;j++){W h=bs[j],r=D(h^u)^D(h)^D(u)^1,mask=W(1)<<j;
    for(int i=35;i>=0;i--)if(r>>i&1){if(mat[i]){r^=mat[i];mask^=ref[i];}else{mat[i]=r;ref[i]=mask;break;}}
    if(!r)kern.push_back(mask);
   }
   W r=D(x0)^D(x0^u),part=0;
   for(int i=35;i>=0;i--)if(r>>i&1){if(!mat[i])break;r^=mat[i];part^=ref[i];}
   if(r)continue;
   std::vector<W> shifts{part};for(W k:kern){auto len=shifts.size();for(unsigned j=0;j<len;j++)shifts.push_back(shifts[j]^k);}
   for(W v:shifts){W x=x0^base[v],y=D(x);auto z=tab.find(y);if(z==tab.end())continue;
    W w=z->second.x[0];pts={x,x^1,x^u,x^u^1,w,w^1};target=y;method="quadratic_conjugation";break;}
  }
  if(!pts.empty()){if(std::set<W>(pts.begin(),pts.end()).size()!=6)throw std::runtime_error("distinct");
   for(W x:pts)if(full(x)!=target)throw std::runtime_error("independent full power");}
  std::cout<<a<<" "<<b<<" "<<d<<" "<<method<<" "<<tries<<" "<<target;for(W x:pts)std::cout<<" "<<x;std::cout<<"\n";
 }
}
