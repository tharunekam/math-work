#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
bool prime(int p){if(p<2)return false;for(int i=2;i<=p/i;i++)if(p%i==0)return false;return true;}
int power(int x,int n,int p){int r=1;while(n){if(n&1)r=int64_t(r)*x%p;n/=2;if(n)x=int64_t(x)*x%p;}return r;}
int unramified(const vector<mpq_class>& v,int start,int stride){
 for(int p=start;p<2000000000;p+=stride)if(prime(p)){
  bool ok=true;for(auto& z:v)if(mpz_divisible_ui_p(z.get_num_mpz_t(),p)||mpz_divisible_ui_p(z.get_den_mpz_t(),p)){ok=false;break;}
  if(ok)return p;
 }
 throw runtime_error("prime unavailable");
}
int mval(const mpq_class& x,int p){return int64_t(mpz_fdiv_ui(x.get_num_mpz_t(),p))*power(mpz_fdiv_ui(x.get_den_mpz_t(),p),p-2,p)%p;}
int primitive(int p){
 int n=p-1;vector<int> fac;
 for(int i=2;i<=n/i;i++)if(n%i==0){fac.push_back(i);while(n%i==0)n/=i;}
 if(n>1)fac.push_back(n);
 for(int i=2;i<p;i++){bool ok=true;for(int q:fac)if(power(i,(p-1)/q,p)==1){ok=false;break;}if(ok)return i;}
 throw runtime_error("no primitive root");
}
struct Entry {uint64_t hash;uint32_t i,j;bool operator<(const Entry& e) const{return hash<e.hash;}};
int main(int argc,char**argv){
 if(argc!=2)return 1;ifstream f(argv[1]);int n;f>>n;vector<mpq_class> u(n);
 for(int i=0;i<n;i++){
  mpz_class a,b,v,z;f>>a>>b>>v>>z;u[i]=mpq_class(a,b);
  for(int t=0,v;t<12;t++)f>>v;
 }
 if(!f)throw runtime_error("bad point input");
 constexpr int buckets=256;int p0=unramified(u,1+3907*256,256),p1=unramified(u,1000000007,2),p2=unramified(u,p1+2,2),g=primitive(p0);
 vector<uint16_t> log(p0);int z=1;
 for(int i=0;i<p0-1;i++){log[z]=i%buckets;z=int64_t(z)*g%p0;}
 vector<vector<int>> by(buckets);vector<int>a(n),ai(n),b(n),bi(n),order(n),index(n);
 iota(index.begin(),index.end(),0);sort(index.begin(),index.end(),[&](int i,int j){return u[i]<u[j];});for(int i=0;i<n;i++)order[index[i]]=i;
 for(int i=0;i<n;i++){by[log[mval(u[i],p0)]].push_back(i);a[i]=mval(u[i],p1);b[i]=mval(u[i],p2);ai[i]=power(a[i],p1-2,p1);bi[i]=power(b[i],p2-2,p2);}
 uint64_t trials=0,local=0,exact=0,three=0;
 for(int k=0;k<buckets;k++){
  vector<Entry> rows;rows.reserve(1.1*double(n)*n/(2*buckets)+10000);
  for(int s=0;s<buckets;s++)for(int i:by[s])for(int j:by[(s-k+buckets)%buckets])if(order[i]>order[j]){
   uint64_t x=int64_t(a[i])*ai[j]%p1,y=int64_t(b[i])*bi[j]%p2;rows.push_back({(x<<32)|y,uint32_t(i),uint32_t(j)});
  }
  trials+=rows.size();sort(rows.begin(),rows.end());
  for(size_t low=0,high;low<rows.size();low=high){
   for(high=low+1;high<rows.size()&&rows[high].hash==rows[low].hash;high++);
   if(high-low==1)continue;
   local++;
   vector<pair<mpq_class,vector<Entry>>> groups;
   for(size_t i=low;i<high;i++){auto e=rows[i];mpq_class r=u[e.i]/u[e.j];auto it=find_if(groups.begin(),groups.end(),[&](const auto& g){return g.first==r;});if(it==groups.end())groups.push_back({r,{e}});else it->second.push_back(e);}
   for(const auto& cl:groups)if(cl.second.size()>=2){
    exact++;three+=cl.second.size()>=3;cout<<cl.first<<" "<<cl.second.size();for(auto e:cl.second)cout<<" "<<e.i<<" "<<e.j;cout<<'\n';
   }
  }
 }
 if(trials!=uint64_t(n)*(n-1)/2)throw runtime_error("incomplete quotient partition");
 cerr<<"positive lower roots "<<n<<" unordered ratios >1 "<<trials<<" residue primes "<<p0<<" "<<p1<<" "<<p2<<" double-hash collisions "<<local<<" repeated exact classes "<<exact<<" triple classes "<<three<<'\n';
}
