#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
struct Pt { int x=-1,y=0; };
struct Pair { int u=-1,v=-1; }; // finite cube values, or both unknown
int norm(int x,int p){x%=p;return x<0?x+p:x;}
struct Prime {
 int p;std::vector<int> inv,cube;std::vector<bool> iscube;
 Prime(int p_):p(p_),inv(p),cube(p),iscube(p){
  inv[1]=1;for(int x=2;x<p;x++)inv[x]=p-(p/x)*inv[p%x]%p;
  for(int x=0;x<p;x++){cube[x]=int64_t(x)*x%p*x%p;iscube[cube[x]]=true;}
 }
 Pt add(Pt a,Pt b)const{
  if(a.x<0)return b;if(b.x<0)return a;
  if(a.x==b.x&&norm(a.y+b.y,p)==0)return {};
  int s=(a.x==b.x?(3*a.x*a.x%p)*inv[2*a.y%p]:norm(b.y-a.y,p)*inv[norm(b.x-a.x,p)])%p;
  int x=norm(s*s-a.x-b.x,p);return {x,norm(s*(a.x-x)-a.y,p)};
 }
 std::vector<Pair> multiples(int a,int b,int B)const{
  std::vector<Pair> out(B+1);
  if(a<0||b<0)return out;
  int d=(cube[a]+cube[b])%p, s=(a+b)%p;if(!d||!s)return out;
  Pt G{12*d%p*inv[s]%p,norm(36*d%p*norm(a-b,p)%p*inv[s],p)},P{};
  if(norm(G.y*G.y-int64_t(G.x)*G.x%p*G.x%p+432*(d*d%p),p))throw std::runtime_error("curve");
  for(int i=1;i<=B;i++){
   P=add(P,G);if(P.x<=0)continue;
   int den=inv[6*P.x%p], u=norm(36*d+P.y,p)*den%p,v=norm(36*d-P.y,p)*den%p;
   if(i==1&&(u!=a||v!=b))throw std::runtime_error("seed");
   out[i]={cube[u],cube[v]};
  }
  return out;
 }
};
struct Local {int total;std::array<std::vector<Pair>,3> axes;};
int main(int argc,char**argv){
 if(argc!=3)return 2;int B=std::atoi(argv[2]);if(B<2||B>300)return 2;
 std::vector<Prime> primes;
 for(int p=7;primes.size()<40;p+=6){bool good=true;for(int j=2;j*j<=p;j++)if(p%j==0)good=false;if(good)primes.emplace_back(p);}
 std::ifstream in(argv[1]);int D,a,b,c,q;
 uint64_t rows=0,tested=0,passed=0,controls=0;
 while(in>>D>>a>>b>>c>>q){rows++;std::vector<Local> local;
  int roots[3]={a,b,c};
  for(const Prime& pr:primes){
   int x[3];for(int k=0;k<3;k++)x[k]=q%pr.p?roots[k]%pr.p*pr.inv[q%pr.p]%pr.p:-1;
   Local l;l.total=D%pr.p;
   for(int k=0;k<3;k++)l.axes[k]=pr.multiples(x[(k+1)%3],x[(k+2)%3],B);
   local.push_back(std::move(l));
  }
  auto test=[&](int k,int j,int n,int m,int rev){
   for(unsigned ip=0;ip<primes.size();ip++){
    const auto& l=local[ip];const auto& pr=primes[ip];Pair L=l.axes[k][n],R=l.axes[j][m];
    if(L.u<0||R.u<0)continue;if(rev)std::swap(R.u,R.v);
    if(!pr.iscube[norm(l.total-L.u-R.u,pr.p)]||!pr.iscube[norm(l.total-L.v-R.v,pr.p)])return false;
   }return true;
  };
  for(int k=0;k<3;k++){int j=(k+1)%3;
   if(!test(k,j,1,1,0))throw std::runtime_error("cyclic Latin control dropped");
   controls++;
   for(int n=2;n<=B;n++)for(int m=2;m<=B;m++)for(int rev=0;rev<=1;rev++){
    tested++;if(test(k,j,n,m,rev)){passed++;std::cout<<D<<' '<<a<<' '<<b<<' '<<c<<' '<<q<<' '<<k<<' '<<n<<' '<<m<<' '<<rev<<'\n';}
   }
  }
 }
 std::cerr<<"rows "<<rows<<" bound "<<B<<" primes "<<primes.size()<<" Latin controls "<<controls<<" proposed seven-root oriented extensions "<<tested<<" two-cube modular survivors "<<passed<<"\n";
}
