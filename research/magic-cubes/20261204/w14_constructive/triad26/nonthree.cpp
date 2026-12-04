#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct P {int x=-1,y=0;bool operator==(const P&)const=default;};
int mod(int64_t a,int p){int n=a%p;return n<0?n+p:n;}
int inv(int a,int p){
 int t=0,n=1,r=p,b=mod(a,p);while(b){int q=r/b,v=r%b;r=b;b=v;v=t-q*n;t=n;n=v;}if(r!=1)throw runtime_error("bad division");return mod(t,p);
}
P add(P a,P b,int p){
 if(a.x<0)return b;if(b.x<0)return a;if(a.x==b.x&&(a.y+b.y)%p==0)return {};
 int m=a.x==b.x?mod(3LL*a.x%p*a.x%p*inv(2*a.y,p),p):mod(int64_t(b.y-a.y)*inv(b.x-a.x,p),p);
 int x=mod(int64_t(m)*m-a.x-b.x,p);return{x,mod(int64_t(m)*(a.x-x)-a.y,p)};
}
P mul(P a,int n,int p){P b;while(n){if(n&1)b=add(b,a,p);n>>=1;if(n)a=add(a,a,p);}return b;}
bool prime(int n){if(n<=1)return false;for(int a=2;a<=n/a;a++)if(n%a==0)return false;return true;}
int reduce(const mpq_class& q,int p){return mod(int64_t(mpz_fdiv_ui(q.get_num_mpz_t(),p))*inv(mpz_fdiv_ui(q.get_den_mpz_t(),p),p),p);}
int main(int argc,char** argv){
 if(argc!=2)return 1;ifstream f(argv[1]);mpz_class d;int r,cap;f>>d>>r>>cap;
 vector<array<mpq_class,2>> gs(r);for(auto& a:gs)f>>a[0]>>a[1];if(!f)throw runtime_error("invalid input");
 int total=0,maxp=0;
 for(int l=2;l<=cap;l++)if(l!=3&&prime(l)){
  vector<vector<int>> echelon(r);int rank=0;
  for(int k=1;rank<r;k++){
   int p=k*l-1;if(k>50000)throw runtime_error("prime search bound");if(p<=3||p%3!=2||k%l==0||!prime(p)||mpz_fdiv_ui(d.get_mpz_t(),p)==0)continue;
   vector<P> pts;for(auto& a:gs)pts.push_back(mpz_divisible_ui_p(a[0].get_den_mpz_t(),p)?P{}:mul({reduce(a[0],p),reduce(a[1],p)},k,p));
   auto it=find_if(pts.begin(),pts.end(),[](P a){return a.x>=0;});if(it==pts.end())continue;
   P g=*it;if(mul(g,l,p).x>=0)throw runtime_error("wrong torsion");
   vector<int> row(r,-1);P h;
   for(int j=0;j<l;j++){for(int i=0;i<r;i++)if(pts[i]==h)row[i]=j;h=add(h,g,p);}
   if(find(row.begin(),row.end(),-1)!=row.end())throw runtime_error("missing log");vector<int>a=row;
   for(int j=0;j<r;j++)if(a[j]){
    if(echelon[j].empty()){
     int z=inv(a[j],l);for(int& v:a)v=mod(int64_t(v)*z,l);echelon[j]=a;
     cout<<l<<' '<<p;for(int v:row)cout<<' '<<v;cout<<'\n';rank++;maxp=max(maxp,p);break;
    }
    int scale=a[j];for(int h=j;h<r;h++)a[h]=mod(a[h]-int64_t(scale)*echelon[j][h],l);
   }
  }
  total++;
 }
 cerr<<"individual index primes certified "<<total<<" index bound "<<cap<<" maximum reduction prime "<<maxp<<" independent rows per prime "<<r<<"\n";
}
