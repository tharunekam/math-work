#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct F{
 int n,Q,M,red;vector<int> ex,lg;
 F(int n):n(n),Q(1<<n),M(Q-1),ex(2*M),lg(Q) {
  for(red=1;red<Q;red+=2){int x=1,i=0;for(;i<M;++i){ex[i]=x;lg[x]=i;x*=2;if(x&Q)x^=Q|red;if(x==1)break;}if(i==M-1&&x==1)break;}
  if(red>=Q)throw runtime_error("primitive");
  copy_n(ex.begin(),M,ex.begin()+M);
 }
 int mul(int x,int y)const{int v=0;while(y){if(y&1)v^=x;y/=2;x*=2;if(x&Q)x^=Q|red;}return v;}
 int slow(int x,int e)const{int v=1;for(;e;e/=2,x=mul(x,x))if(e&1)v=mul(x,v);return v;}
 int pw(int x,int e)const{return x?ex[(int64_t(lg[x])*e)%M]:0;}
 int rot(int d)const{int b=d;for(int i=1;i<n;++i){d=((d*2)&M)+(d>>(n-1));b=min(b,d);}return b;}
 int inv(int a)const{int64_t p=a,q=M,u=1,v=0;while(q){int64_t t=p/q;int64_t r=p-t*q;p=q;q=r;r=u-t*v;u=v;v=r;}return int((u%M+M)%M);}
 vector<int> spectrum(int d)const{vector<int> s(Q);for(int x=0;x<Q;x+=2)s[pw(x,d)^pw(x^1,d)]+=2;return s;}
};
int main(){
 F a(6),b(9),f(18);
 cerr<<"models "<<a.red<<" "<<b.red<<" "<<f.red<<"\n";
 auto valid=[](const F&g){vector<bool> ok(g.M);for(int d=1;d<g.M;++d)if(gcd(d,g.M)==1){auto s=g.spectrum(d);ok[d]=*max_element(s.begin(),s.end())<=4;}return ok;};
 auto aa=valid(a),bb=valid(b); vector<array<int,3>> tab(f.Q); vector<int> ep(f.Q), cnt(f.Q);
 vector<int> pass;int epoch=0,total=0,inv=0,proj=0,direct=0,good=0;
 for(int d=1;d<f.M;++d){if(gcd(d,f.M)!=1||f.rot(d)!=d)continue;++total;
  if(!aa[d%a.M]||!bb[d%b.M])continue;++proj;
  int v=f.rot(f.inv(d));if(v<d)continue;
  ++inv;++epoch;bool found=false;
  for(int x=0;x<f.Q;x+=2){int z=f.pw(x,d)^f.pw(x^1,d);
   if(ep[z]!=epoch){ep[z]=epoch;cnt[z]=0;}
   tab[z][cnt[z]++]=x;
   if(cnt[z]==3){auto h=tab[z];
    for(int u:h)if((f.slow(u,d)^f.slow(u^1,d))!=z)throw runtime_error("independent exponentiation");
    if(h[0]==h[1]||h[1]==h[2]||h[0]==h[2])throw runtime_error("repeated inputs");
    cout<<d<<" "<<v<<" "<<z<<" "<<h[0]<<" "<<h[1]<<" "<<h[2]<<"\n";
    ++direct;found=true;break;
   }
  }
  if(!found){auto s=f.spectrum(d);int delta=*max_element(s.begin(),s.end());if(delta!=4)throw runtime_error("unexpected low uniformity");pass.push_back(d);if(v!=d)pass.push_back(v);}
 }
 sort(pass.begin(),pass.end());cerr<<"unit orbits "<<total<<" after six/nine "<<proj<<" inverse reduced "<<inv<<" directly excluded "<<direct<<" survivors "<<pass.size()<<"\n";for(int d:pass)cerr<<d<<" ";cerr<<"\n";
}
