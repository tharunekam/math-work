#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int dim=16,checks=20,half=6561;
const int support[dim]={3,5,7,13,19,23,31,43,59,61,73,79,103,109,157,457};
bool prime(int p){for(int i=2;i<=p/i;i++)if(p%i==0)return false;return p>=2;}
int power(int x,int n,int p){int u=1;while(n){if(n%2)u=int64_t(u)*x%p;n/=2;if(n)x=int64_t(x)*x%p;}return u;}
struct Local{int p;array<int,dim> row{};vector<uint8_t> ch;vector<int> u3;};
bool independent(array<int,dim> a,vector<array<int,dim>>& basis){
 for(int i=0;i<dim;i++)if(a[i]){
  if(basis[i][i]==0){int c=a[i];for(int& u:a)u=c*u%3;basis[i]=a;return true;}
  int c=a[i];for(int j=i;j<dim;j++)a[j]=(a[j]+3-c*basis[i][j]%3)%3;
 }
 return false;
}
Local prep(int p,const vector<mpq_class>& uu){
 Local t;t.p=p;for(const auto& q:uu)if(mpz_divisible_ui_p(q.get_den_mpz_t(),p))return t;
 t.ch.assign(p,3);for(int i=1;i<p;i++)t.ch[int64_t(i)*i%p*i%p]=0;int g=2;
 while(t.ch[g]==0)g++;int gg=int64_t(g)*g%p;
 for(int i=1;i<p;i++)if(t.ch[i]==0){t.ch[int64_t(g)*i%p]=1;t.ch[int64_t(gg)*i%p]=2;}
 for(int j=0;j<dim;j++)t.row[j]=t.ch[support[j]];
 vector<int> iv(p);iv[1]=1;for(int i=2;i<p;i++)iv[i]=p-int64_t(p/i)*iv[p%i]%p;
 for(const auto& q:uu){int a=int64_t(mpz_fdiv_ui(q.get_num_mpz_t(),p))*iv[mpz_fdiv_ui(q.get_den_mpz_t(),p)]%p;t.u3.push_back(int64_t(a)*a%p*a%p);}
 return t;
}
int main(int argc,char** argv){
 if(argc!=2)return 1;ifstream f(argv[1]);int n;f>>n;vector<mpq_class> u(n);for(auto& q:u){mpz_class a,b,c,d;f>>a>>b>>c>>d;q=mpq_class(a,b);for(int t=0,v;t<12;t++)f>>v;}
 vector<array<int,dim>> basis(dim);vector<Local> tables;int p=65001;while(tables.size()<dim+checks){p++;if(p%3!=1||!prime(p))continue;auto t=prep(p,u);if(t.u3.empty())continue;
  if(tables.size()<dim&&!independent(t.row,basis))continue;tables.push_back(move(t));}
 int a[dim][2*dim]{};
 for(int i=0;i<dim;i++){for(int j=0;j<dim;j++)a[i][j]=tables[i].row[j];a[i][i+dim]=1;}
 for(int j=0;j<dim;j++){
  int i=j;while(i<dim&&!a[i][j])i++;if(i==dim)throw runtime_error("singular character matrix");
  swap(a[i],a[j]);int c=a[j][j];for(int& z:a[j])z=c*z%3;
  for(int i=0;i<dim;i++)if(i!=j){int k=a[i][j];for(int t=0;t<2*dim;t++)a[i][t]=(a[i][t]+3-k*a[j][t]%3)%3;}
 }
 array<vector<uint8_t>,checks> left,right;
 for(int k=0;k<checks;k++){
  int w[dim]{};for(int j=0;j<dim;j++)for(int i=0;i<dim;i++)w[j]=(w[j]+tables[k+dim].row[i]*a[i][dim+j])%3;
  left[k].resize(half);right[k].resize(half);
  for(int v=1;v<half;v++){int n=v;for(int j=0;j<8;j++){left[k][v]+=w[j]*(n%3);right[k][v]+=w[8+j]*(n%3);n/=3;}left[k][v]%=3;right[k][v]%=3;}
 }
 uint64_t wild=0,surv=0,eq=0;array<int,16> mult{};mult[0]=1;for(int i=1;i<16;i++)mult[i]=i==8?1:3*mult[i-1];
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int x=0,y=0;bool bad=false;
  for(int k=0;k<dim;k++){auto& t=tables[k];int d=t.u3[i]-t.u3[j];if(d<0)d+=t.p;if(!d){bad=true;break;}int c=t.ch[d];if(k<8)x+=mult[k]*c;else y+=mult[k]*c;}
  bool pass=true;
  if(bad)wild++;
  else for(int k=0;k<checks;k++){auto& t=tables[k+dim];int d=t.u3[i]-t.u3[j];if(d<0)d+=t.p;if(d&&t.ch[d]!=(left[k][x]+right[k][y])%3){pass=false;break;}}
  if(!pass)continue;surv++;
  mpz_class z=u[i].get_num()*u[j].get_den(),v=u[j].get_num()*u[i].get_den(),hi=z*z*z-v*v*v,g=abs(hi),cube=1,rep=1;
  for(int l:support){int e=0;while(mpz_divisible_ui_p(g.get_mpz_t(),l)){g/=l;e++;}for(int q=0;q<e%3;q++)rep*=l;}
  mpz_class root;if(mpz_root(root.get_mpz_t(),g.get_mpz_t(),3)){cout<<i<<' '<<j<<' '<<rep<<'\n';eq++;}
 }
 cerr<<"positive points "<<n<<" perpendicular classes supported at all 16 ordinary conductor primes "<<43046721<<" pairs "<<uint64_t(n)*(n-1)/2<<" good-prime checks "<<tables.size()<<" wildcard exact tests "<<wild<<" all exact tests "<<surv<<" actual supported gaps "<<eq<<'\n';
}
