#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using std::vector;using std::array;using Bit=uint64_t;
int fix(int x,int p){x%=p;return x<0?x+p:x;}
struct Local{
 int p,d,N;vector<int> inv;vector<char> cube;vector<array<int,2>> vals;
 Local(int pp,int dd,const vector<array<mpq_class,2>>&rows):p(pp),d(dd),N(rows.size()),inv(p),cube(p){
  inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-p/i*inv[p%i]%p;
  for(int i=0;i<p;i++)cube[i*i%p*i%p]=1;
  for(auto& row:rows){array<int,2> z;
   for(int i=0;i<2;i++){int den=mpz_fdiv_ui(row[i].get_den_mpz_t(),p),num=mpz_fdiv_ui(row[i].get_num_mpz_t(),p);if(!den){z[i]=-1;continue;}int a=num*inv[den]%p;z[i]=a*a%p*a%p;}
   if((z[0]<0)!=(z[1]<0)||(z[0]>=0&&(z[0]+z[1])%p!=d))throw 1;vals.push_back(z);
  }
 }
};
struct CorePrime{
 const Local* l;int k,total;vector<vector<Bit>> masks;
 CorePrime(const Local& P,int i,int si,int j,int sj):l(&P){
  k=P.vals[i][si]*P.inv[P.vals[j][sj]]%P.p;
  total=(P.vals[i][0]+P.vals[i][1]+k*P.vals[j][1-sj])%P.p;
 }
 bool ok(int lhs,int rh,int rs)const {
  const auto &P=*l;
  int a=P.vals[lhs][0],b=P.vals[lhs][1],c=P.vals[rh][rs],d=P.vals[rh][1-rs];
  if(a<0||c<0)return true;
  return P.cube[fix(total-k*a-c,P.p)]&&P.cube[fix(total-k*b-d,P.p)];
 }
 void make(){
  const auto &P=*l;int W=(2*P.N+63)/64;masks.resize(P.p+1);
  for(int idx=0;idx<P.N;idx++){
   int h=P.vals[idx][0]+1;if(!masks[h].empty())continue;
   masks[h].resize(W);
   for(int j=0;j<P.N;j++)for(int dir=0;dir<2;dir++)if(ok(idx,j,dir)){
    int id=2*j+dir;masks[h][id/64]|=Bit(1)<<(id%64);
   }
  }
 }
};
bool isp(int n){for(int k=2;k*k<=n;k++)if(n%k==0)return false;return true;}
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream in(argv[1]);int nstart=atoi(argv[2]);vector<array<mpq_class,2>> q;
 mpz_class a,b,c,e,D("13293998056584952174157235");while(in>>a>>b>>c>>e){
  if(a<=0||b<=0||c<=0||e<=0||a*e>=c*b||a*a*a*e*e*e+c*c*c*b*b*b!=D*b*b*b*e*e*e)return 3;
  q.push_back({mpq_class(a,b),mpq_class(c,e)});
 }
 vector<Local> qs;for(int p=13;qs.size()<46;p+=6)if(isp(p)&&mpz_fdiv_ui(D.get_mpz_t(),p))qs.emplace_back(p,mpz_fdiv_ui(D.get_mpz_t(),p),q);
 int N=q.size(),W=(2*N+63)/64;
 for(int i=0;i<nstart;i++)for(int j=i+1;j<nstart;j++)for(int si=0;si<2;si++)for(int sj=0;sj<2;sj++){
  vector<CorePrime> f;for(auto &s:qs)if(s.vals[i][si]>0&&s.vals[j][sj]>0)f.emplace_back(s,i,si,j,sj);
  if(f.size()<16)return 4;for(int k=0;k<7;k++)f[k].make();
  uint64_t before=0,after=0;
  for(int k=0;k<N;k++)if(k!=j){
   vector<const Bit*> ptrs;for(int t=0;t<7;t++)ptrs.push_back(f[t].masks[f[t].l->vals[k][0]+1].data());
   for(int w=0;w<W;w++){
    Bit z=ptrs[0][w];for(int t=1;t<7;t++)z&=ptrs[t][w];
    if(w==2*i/64)z&=~(Bit(3)<<(2*i%64));before+=std::popcount(z);
    while(z){int v=w*64+std::countr_zero(z);z&=z-1;bool live=true;
     for(size_t t=7;t<f.size();t++)if(!f[t].ok(k,v/2,v%2)){live=false;break;}
     if(live){after++;std::cerr<<"residual "<<i<<' '<<j<<' '<<si<<' '<<sj<<' '<<k<<' '<<v<<'\n';}
    }
   }
  }
  std::cout<<i<<' '<<j<<' '<<si<<' '<<sj<<' '<<f.size()<<' '<<before<<' '<<after<<'\n';
 }
}
