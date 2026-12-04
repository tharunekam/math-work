// Exact search on the ternary cubic models, enumerating projective residues.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <cstdint>
using i64=std::int64_t;using wide=__int128;
using Co=std::array<i64,10>;
template<class T>T f(Co c,T x,T y,T z){
 return c[0]*x*x*x+(c[1]*y+c[2]*z)*x*x+(c[3]*y*y+c[4]*y*z+c[5]*z*z)*x+c[6]*y*y*y+c[7]*y*y*z+c[8]*y*z*z+c[9]*z*z*z;
}
int mod(i64 x,int p){int v=x%p;return v<0?v+p:v;}
struct T{int p;std::vector<std::vector<int>> v;std::vector<int> inv;double rate;};
T table(Co c,int p) {
 T t{p,std::vector<std::vector<int>>(p+1),std::vector<int>(p)};t.inv[1]=1;
 for(int i=2;i<p;i++)t.inv[i]=p-i64(p/i)*t.inv[p%i]%p;
 for(auto &a:c)a=mod(a,p);
 int n=0;
 for(int j=0;j<=p;j++){for(int x=0;x<p;x++)if(f<i64>(c,x,(j==p?1:j),(j==p?0:1))%p==0)t.v[j].push_back(x);n+=!t.v[j].empty();}
 t.rate=double(n)/(p+1);
 return t;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;int H=std::stoi(argv[1]),target,m,n;Co c;
 while(std::cin>>target>>m>>n){
  for(auto &a:c)std::cin>>a;
  std::vector<T> tabs;
  bool no=false;
  for(int p:{3,7,31,61,193,1063,3331,4483,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,197,199,211}) {
   if(c[0]%p==0)continue;
   T t=table(c,p);if(!t.rate){std::cout<<"locally empty "<<target<<" "<<m<<" "<<n<<" prime "<<p<<std::endl;no=true;break;} if(p>60&&p<250)tabs.push_back(std::move(t));
  }
  if(no)continue;
  std::sort(tabs.begin(),tabs.end(),[](const T&a,const T&b){return a.rate<b.rate;});
  if(tabs.size()<2)return 3;auto& a=tabs[0];auto& b=tabs[1];int N=a.p*b.p,inv=b.inv[a.p%b.p]; i64 tested=0;
  for(int z=0;z<=H;z++){
   int za=mod(z,a.p),zb=mod(z,b.p);
   for(int y=-H;y<=H;y++){
    if(!y&&!z)continue;int ya=mod(y,a.p),yb=mod(y,b.p);if((!za&&!ya)||(!zb&&!yb))continue;
    auto &va=a.v[za?ya*a.inv[za]%a.p:a.p],&vb=b.v[zb?yb*b.inv[zb]%b.p:b.p]; if(va.empty()||vb.empty())continue;
    for(int qa:va)for(int qb:vb){
     int u=qa*(za?za:ya)%a.p,v=qb*(zb?zb:yb)%b.p;
     int root=u+a.p*mod((v-u)*inv,b.p);
     for(int x=mod(root+H,N)-H;x<=H;x+=N){
      tested++;if(!f<wide>(c,x,y,z)&&std::gcd(x,std::gcd(y,z))==1)std::cout<<"POINT "<<target<<" units "<<m<<" "<<n<<" ternary "<<x<<" "<<y<<" "<<z<<std::endl;
     }
    }
   }
  }
  std::cout<<"tested "<<target<<" "<<m<<" "<<n<<" height "<<H<<" exact projects "<<tested<<std::endl;
 }
}
