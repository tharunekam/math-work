#define main unused_archived_support_main
#include "supported_axes.cpp"
#undef main
using Pair=std::array<mpq_class,2>;
struct R{int x=-1,y=0;};
struct Table{
 int p;std::vector<int> inv,u,v,uc;std::vector<uint8_t> good;
 int mod(int64_t x)const{int r=x%p;return r<0?r+p:r;}
 int cb(int x)const{return int64_t(x)*x%p*x%p;}
 int red(const mpq_class&q)const{return mpz_fdiv_ui(q.get_num_mpz_t(),p)*uint64_t(inv[mpz_fdiv_ui(q.get_den_mpz_t(),p)])%p;}
 bool init(int m,const std::vector<Pair>& rows){
  p=m;for(const auto& g:rows)for(const auto& q:g)if(mpz_divisible_ui_p(q.get_den_mpz_t(),p))return false;
  inv.resize(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-int64_t(p/i)*inv[p%i]%p;
  std::vector<int> tally(p);for(auto& s:rows){u.push_back(red(s[0]));v.push_back(red(s[1]));uc.push_back(cb(u.back()));tally[uc.back()]++;}
  for(int c:uc)good.push_back(tally[c]==1);return true;
 }
 R raw(int a,int b)const{int s=(int64_t(a)*a+int64_t(a)*b+int64_t(b)*b)%p;return {12*s%p,int(int64_t(36)*(a+b)*s%p)};}
 R plus(R a,R b)const{
  if(a.x<0)return b;if(b.x<0)return a;if(a.x==b.x&&(a.y+b.y)%p==0)return {};
  int m=a.x==b.x?int(3*int64_t(a.x)*a.x%p*inv[2*a.y%p]%p):mod(int64_t(b.y-a.y)*inv[mod(b.x-a.x)]);
  int x=mod(int64_t(m)*m-a.x-b.x);return{x,mod(int64_t(m)*(a.x-x)-a.y)};
 }
 R neg(R a)const{return a.x<0?a:R{a.x,a.y?p-a.y:0};}
 void keys(int i,int j,std::array<int,8>& w)const{
  int g=mod(uc[j]-uc[i]);R A=raw(u[j],u[i]),B=raw(v[j],v[i]);
  std::array<R,4> P={plus(A,A),plus(B,B),plus(A,B),plus(A,neg(B))};
  for(int k=0;k<4;k++){
   R t=P[k];if(t.x<=0){w[2*k]=w[2*k+1]=p;continue;}
   int l=mod(int64_t(t.y-36*g)*inv[6*t.x%p]),c=cb(l);
   w[2*k]=mod(c-uc[i]);w[2*k+1]=mod(-c-uc[j]);
  }
 }
};
#ifndef PERP_JOIN_CHECK
int main(int argc,char**argv){
 if(argc!=2 && argc!=4)return 1;std::ifstream f(argv[1]);int n;f>>n;std::vector<Pair> rows(n);
 for(auto& q:rows){mpz_class a,b,c,d;f>>a>>b>>c>>d;q={mpq_class(a,b),mpq_class(c,d)};for(int t=0,v;t<12;t++)f>>v;}
 if(!f)throw std::runtime_error("bad input");std::vector<Table> ts;std::vector<int> ct(n);
 for(int p=2000001;*min_element(ct.begin(),ct.end())<2;p++)if(p%3==1&&prime(p)){Table t;if(!t.init(p,rows))continue;for(int i=0;i<n;i++)ct[i]+=t.good[i];ts.push_back(std::move(t));}
 int cap=1;while(cap<32*n)cap*=2;std::vector<int> epoch(cap,-1),head(cap),next(8*n);std::vector<uint64_t> key(cap);
 int low=argc==4?std::stoi(argv[2]):0,high=argc==4?std::stoi(argv[3]):n;if(low<0||high>n||low>=high)return 2;uint64_t hits=0,entries=0;
 for(int i=low;i<high;i++){
  int a=0;while(!ts[a].good[i])a++;int b=a+1;while(!ts[b].good[i])b++;
  auto& A=ts[a];auto& B=ts[b];
  for(int j=0;j<n;j++)if(j!=i){
   std::array<int,8> u,v;A.keys(i,j,u);B.keys(i,j,v);
   for(int k=0;k<8;k++){
    uint64_t z=uint64_t(u[k])*(B.p+1)+v[k],h=z;h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;h*=0x94d049bb133111ebULL;h^=h>>31;int t=h&(cap-1);
    while(epoch[t]==i&&key[t]!=z)t=(t+1)&(cap-1);
    if(epoch[t]!=i){epoch[t]=i;key[t]=z;head[t]=-1;}
    for(int o=head[t];o>=0;o=next[o])if(o/8!=j){std::cout<<i<<' '<<o/8<<' '<<o%8<<' '<<j<<' '<<k<<'\n';hits++;}
    next[8*j+k]=head[t];head[t]=8*j+k;entries++;
   }
  }
  if((i+1)%2500==0)std::cerr<<"pivots "<<i+1<<" pairs "<<hits<<std::endl;
 }
 std::cerr<<"completed range ["<<low<<","<<high<<") "<<high-low<<" independent pivots "<<entries<<" signed transverse shifts "<<hits<<" matched pairs"<<std::endl;
}
#endif
