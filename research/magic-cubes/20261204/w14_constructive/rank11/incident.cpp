#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
int mod(int64_t x,int p){int y=x%p;return y<0?y+p:y;}
bool prime(int p){if(p<2)return false;for(int i=2;i<=p/i;i++)if(p%i==0)return false;return true;}
struct Point{int x=-1,y=0;};
struct Incidence{
 int p,dc,nw;vector<int> inv,lo,hi,lo3,cube;vector<uint64_t> masks;
 int reduce(mpq_class q)const{int n=mpz_fdiv_ui(q.get_num_mpz_t(),p),m=mpz_fdiv_ui(q.get_den_mpz_t(),p);return m?n*inv[m]%p:-1;}
 Point neg(Point a)const{return a.x<0?a:Point{a.x,(p-a.y)%p};}
 Point add(Point a,Point b)const{
  if(a.x<0)return b;if(b.x<0)return a;if(a.x==b.x&&(a.y+b.y)%p==0)return {};
  int m=a.x==b.x?3*a.x*a.x%p*inv[2*a.y%p]%p:mod((b.y-a.y)*inv[mod(b.x-a.x,p)],p);
  int x=mod(m*m-a.x-b.x,p);return {x,mod(m*(a.x-x)-a.y,p)};
 }
 int cub(int x)const{return int64_t(x)*x%p*x%p;}
 Point raw(int a,int b)const{int s=(a*a+a*b+b*b)%p;return {12*s%p,36*(a+b)%p*s%p};}
 void prepare(int prime,int d,const vector<array<mpq_class,2>>& pts){
  p=prime;dc=d;inv.resize(p);inv[1]=1;for(int x=2;x<p;x++)inv[x]=p-(p/x)*inv[p%x]%p;
  cube.assign(p,0);for(int x=0;x<p;x++)cube[cub(x)]=1;
  for(auto& t:pts){int a=reduce(t[0]),b=reduce(t[1]);lo.push_back(a);hi.push_back(b);lo3.push_back(a<0?-1:cub(a));}
  int n=pts.size();nw=(n+63)/64;masks.assign((p+1)*nw,0);
  for(int s=0;s<=p;s++)for(int i=0;i<n;i++)if(s==p||lo3[i]<0||cube[(lo3[i]+s)%p])masks[s*nw+i/64]|=uint64_t(1)<<(i%64);
 }
 vector<int> shifts(int i,int j,int h,const vector<pair<int,int>>& coeff)const{
  vector<int> out;
  if(lo[i]<0||lo[j]<0||hi[i]<0||hi[j]<0||lo3[i]==lo3[j])return vector<int>(coeff.size(),p);
  int g=mod(lo3[j]-lo3[i],p);
  Point A=raw(lo[j],lo[i]),B=raw(hi[j],hi[i]);vector<Point> ah(2*h+1),bh(2*h+1);
  for(int k=1;k<=h;k++){ah[h+k]=add(ah[h+k-1],A);ah[h-k]=neg(ah[h+k]);bh[h+k]=add(bh[h+k-1],B);bh[h-k]=neg(bh[h+k]);}
  for(auto [a,b]:coeff){
   Point W=add(ah[a+h],bh[b+h]);if(W.x<=0){out.push_back(p);continue;}
   int v=mod(W.y-36*g,p)*inv[6*W.x%p]%p;out.push_back(mod(cub(v)-lo3[i],p));
  }
  return out;
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 1;ifstream f(argv[1]);int n,ncore=stoi(argv[2]),h=stoi(argv[3]);f>>n;
 vector<array<mpq_class,2>> pts(n);for(auto& q:pts){mpz_class a,b,c,d;f>>a>>b>>c>>d;q={mpq_class(a,b),mpq_class(c,d)};for(int i=0,v;i<12;i++)f>>v;}
 if(!f||ncore>n)throw runtime_error("bad input");
 mpz_class D("13293998056584952174157235");vector<Incidence> local;
 for(int p=61;local.size()<47;p+=6)if(prime(p)&&mpz_fdiv_ui(D.get_mpz_t(),p)){Incidence s;s.prepare(p,mpz_fdiv_ui(D.get_mpz_t(),p),pts);local.push_back(move(s));}
 vector<pair<int,int>> co;for(int a=-h;a<=h;a++)for(int b=-h;b<=h;b++)if((a||b)&&!(a==1&&b==0)&&!(a==0&&b==1))co.emplace_back(a,b);
 int nw=local[0].nw;uint64_t ordinary=0,degen=0,hits=0;
 for(int i=0;i<ncore;i++)for(int j=i+1;j<ncore;j++){
  vector<vector<int>> shifts;for(auto& t:local)shifts.push_back(t.shifts(i,j,h,co));
  for(size_t k=0;k<co.size();k++){
   vector<const uint64_t*> weights;bool genuine=false;
   for(size_t q=0;q<local.size();q++){
    const auto& t=local[q];int s=shifts[q][k];if(s!=0&&s!=t.dc&&s<t.p)genuine=true;
    if(s!=0&&s!=t.dc&&s<t.p)weights.push_back(&t.masks[s*nw]);
   }
   if(!genuine){cout<<"unresolved "<<i<<' '<<j<<' '<<co[k].first<<' '<<co[k].second<<'\n';degen++;continue;}
   ordinary++;
   for(int z=0;z<nw;z++){
    uint64_t mask=weights[0][z];for(size_t c=1;mask&&c<weights.size();c++)mask&=weights[c][z];
    if(z==i/64)mask&=~(uint64_t(1)<<(i%64));if(z==j/64)mask&=~(uint64_t(1)<<(j%64));
    while(mask){int r=z*64+countr_zero(mask);mask&=mask-1;hits++;cout<<"candidate "<<i<<' '<<j<<' '<<co[k].first<<' '<<co[k].second<<' '<<r<<'\n';}
   }
  }
 }
 cerr<<"positive Fermat rows "<<n<<" shortest core rows "<<ncore<<" coefficient radius "<<h<<" perpendicular candidates guaranteed nonoriginal "<<ordinary<<" unresolved shifts "<<degen<<" remaining corners screened "<<ordinary*uint64_t(n-2)<<" good primes "<<local.size()<<" residual row-point candidates "<<hits<<'\n';
}
