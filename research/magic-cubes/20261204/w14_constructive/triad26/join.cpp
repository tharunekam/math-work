#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Ratio{mpz_class n,d;};
struct Local{
 int p;vector<int> first;vector<uint64_t> second;
};
bool prime(int p){for(int j=2;j*j<=p;j++)if(p%j==0)return false;return p>1;}
vector<Ratio> readrows(const string& path){
 ifstream f(path);vector<Ratio> out;string line;
 while(getline(f,line)){if(line.starts_with("STATS"))break;istringstream L(line);mpz_class a,b,c,d;Ratio r;if(!(L>>a>>b>>c>>d>>r.n>>r.d))throw runtime_error("invalid ordinary input");out.push_back(r);}
 return out;
}
int cb(int x,int p){return int64_t(x)*x%p*x%p;}
int main(int argc,char**argv){
 if(argc!=4)return 2;auto a=readrows(argv[1]),b=readrows(argv[2]);mpz_class D(argv[3]);
 int m=b.size()*2,nw=(m+63)/64;vector<Local> local;
 for(int p=7;local.size()<35;p+=6)if(prime(p)&&mpz_fdiv_ui(D.get_mpz_t(),p)){
  Local t;t.p=p;unsigned md=mpz_fdiv_ui(D.get_mpz_t(),p);vector<int> inv(p),valid(p);inv[1]=1;for(int j=2;j<p;j++)inv[j]=p-int64_t(p/j)*inv[p%j]%p;for(int j=0;j<p;j++)valid[md*cb(j,p)%p]=1;
  for(const auto& q:a){int n=mpz_fdiv_ui(q.n.get_mpz_t(),p),d=mpz_fdiv_ui(q.d.get_mpz_t(),p);t.first.push_back(d?cb(n*inv[d]%p,p):p);}
  vector<int> aa(m),bb(m);for(int j=0;j<m;j++){int n=cb(mpz_fdiv_ui(b[j/2].n.get_mpz_t(),p),p),d=cb(mpz_fdiv_ui(b[j/2].d.get_mpz_t(),p),p);aa[j]=(j%2?d:n);bb[j]=(j%2?n:d);}
  t.second.assign((p+1)*nw,0);
  for(int x=0;x<=p;x++){if(x&&x<p&&!any_of(inv.begin()+1,inv.end(),[&](int z){return cb(z,p)==x;}))continue;for(int j=0;j<m;j++)if(valid[x==p?aa[j]:(x*aa[j]+bb[j])%p])t.second[x*nw+j/64]|=uint64_t(1)<<(j%64);}
  local.push_back(move(t));
 }
 uint64_t tests=0,passed=0;std::array<int,35> order{};
 for(size_t i=0;i<a.size();i++){
  iota(order.begin(),order.end(),0);array<const uint64_t*,35> mask{};for(int k=0;k<35;k++)mask[k]=&local[k].second[local[k].first[i]*nw];
  for(int w=0;w<nw;w++){uint64_t u=mask[0][w];for(int k=1;u&&k<35;k++)u&=mask[k][w];while(u){int j=64*w+std::countr_zero(u);u&=u-1;cout<<i<<' '<<j/2<<' '<<j%2<<'\n';passed++;}}
 }
 cerr<<"first unordered positive pairs "<<a.size()<<" second "<<b.size()<<" orientations modulo simultaneous inversion 2 tested "<<uint64_t(a.size())*m<<" good primes "<<local.size()<<" survivors "<<passed<<'\n';
}
