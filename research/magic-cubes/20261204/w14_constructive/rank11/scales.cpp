#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
uint32_t u32(ifstream& in){uint32_t n;in.read(reinterpret_cast<char*>(&n),4);return n;}
int mod(int a,int p){return a<0?(a%p+p)%p:a%p;}
struct Local{
 int p,t,nw;vector<int> cube,kt;vector<uint64_t> mask;
 bool test(int a,int b,int j)const{
  int k=kt[j];if(a<0||b<0||k<0)return true;
  int y=mod(a+k*(b-a),p);
  for(int h:{t,-t}){
   int den=mod(a+h,p),num=mod(y+h,p);if(!cube[int64_t(num)*den%p*den%p])return false;
  }return true;
 }
 const uint64_t* row(int a,int b)const{return &mask[((a+1)*(p+1)+b+1)*nw];}
 void create(const vector<pair<int,int>>& ks,bool precompute){
  nw=(ks.size()+63)/64;cube.assign(p,0);vector<int> inverse(p);
  for(int a=1;a<p;a++){cube[int64_t(a)*a%p*a%p]=1;inverse[a]=a==1?1:p-int64_t(p/a)*inverse[p%a]%p;}cube[0]=1;
  for(auto [u,v]:ks){int k=mod(u,p)*inverse[v%p]%p;kt.push_back(v%p?int64_t(k)*k%p*k%p:-1);}
  if(!precompute)return;
  mask.assign((p+1)*(p+1)*nw,0);
  for(int a=-1;a<p;a++)for(int b=-1;b<p;b++)for(size_t j=0;j<kt.size();j++)
    if(test(a,b,j))mask[((a+1)*(p+1)+b+1)*nw+j/64]|=uint64_t(1)<<(j%64);
 }
};
struct Point{array<int8_t,12> coeff;vector<int16_t> y;};
int main(int argc,char**argv){
 if(argc!=3)return 1;
 ifstream f(argv[1],ios::binary);int B=stoi(argv[2]);vector<pair<int,int>> ks;
 for(int a=2;a<=B;a++)for(int b=1;b<a;b++)if(gcd(a,b)==1)ks.emplace_back(a,b);
 int np=u32(f),nout=u32(f),nc=u32(f);vector<Local> pp(np);const int pre=5;
 for(int z=0;z<np;z++){auto& p=pp[z];p.p=u32(f);p.t=u32(f);p.create(ks,z<pre);}
 uint64_t nb=0,hits=0;
 for(int c=0;c<nc;c++){
  int n=u32(f);vector<Point> pts(n);for(auto& P:pts){
   f.read(reinterpret_cast<char*>(P.coeff.data()),12);P.y.resize(np);f.read(reinterpret_cast<char*>(P.y.data()),2*np);}
  nb+=uint64_t(n)*(n?n-1:0);
  for(int i=0;i<n;i++)for(int h=0;h<n;h++)if(i!=h){
   const auto& a=pts[i];const auto& b=pts[h];array<const uint64_t*,pre> bits;
   for(int t=0;t<pre;t++)bits[t]=pp[t].row(a.y[t],b.y[t]);
   for(int w=0;w<pp[0].nw;w++){
    uint64_t mask=bits[0][w]&bits[1][w]&bits[2][w]&bits[3][w]&bits[4][w];
    while(mask){int j=w*64+countr_zero(mask);mask&=mask-1;bool ok=true;
     for(int t=pre;t<np;t++)if(!pp[t].test(a.y[t],b.y[t],j)){ok=false;break;}
     if(ok){hits++;cout<<c<<' '<<ks[j].first<<' '<<ks[j].second;for(int v:a.coeff)cout<<' '<<v;for(int v:b.coeff)cout<<' '<<v;cout<<'\n';}
    }
   }
  }
 }
 if(!f)throw runtime_error("incomplete input");
 cerr<<"coset representatives "<<nout<<" ordered pivot-baseline pairs "<<nb<<" positive reduced scales >1 "<<ks.size()<<" trials "<<nb*ks.size()<<" good primes "<<np<<" hits "<<hits<<'\n';
}
