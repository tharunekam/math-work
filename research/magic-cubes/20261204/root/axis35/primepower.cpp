// Prime-power denominator completion above Q0. The proof in README.md
// establishes the finite q and h bounds and the unique third numerator.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using U=uint64_t;using W=__uint128_t;
using F=std::map<U,int>;
static W cube(U x){return W(x)*x*x;}
static U sqroot(W x){U r=U(sqrtl((long double)x));while(W(r)*r>x)--r;while(W(r+1)*(r+1)<=x)++r;return r;}
static std::vector<int> primes;
static void factor(U n,F& f){for(U p:primes){if(p*p>n)break;while(n%p==0){++f[p];n/=p;}}if(n>1)++f[n];}
static std::vector<U> divisors(F f,U lim){std::vector<U> a{1};for(auto [p,e]:f){size_t k=a.size();for(size_t j=0;j<k;++j){U z=a[j];for(int i=0;i<e&&z<=lim/p;++i){z*=p;a.push_back(z);}}}return a;}
struct Power{U q,p,q3;};
int main(int argc,char**argv){if(argc!=5){std::cerr<<"usage: primepower strips.tsv Q0 Qmax witnesses.tsv\n";return 2;}
 U Q0=std::stoull(argv[2]),Qmax=std::stoull(argv[3]);if(Q0<245||Qmax>125000||Qmax<=Q0)return 2;
 constexpr int P=130000;std::vector<bool> composite(P+1);for(int i=2;i<=P;++i)if(!composite[i]){primes.push_back(i);if(i<=P/i)for(int j=i*i;j<=P;j+=i)composite[j]=true;}
 std::vector<Power> qs;for(U p:primes){if(p>Qmax)break;if(p%3!=1)continue;for(U q=p;q<=Qmax;){if(q>Q0)qs.push_back({q,p,U(cube(q))});if(q>Qmax/p)break;q*=p;}}
 std::sort(qs.begin(),qs.end(),[](Power a,Power b){return a.q<b.q;});for(size_t i=1;i<qs.size();++i)assert(qs[i-1].q<qs[i].q);
 std::array<bool,64> square64{};for(U i=0;i<64;++i)square64[i*i%64]=true;
 std::ifstream in(argv[1]);std::ofstream out(argv[4]);if(!in||!out)return 3;
 std::array<U,6>s;U strips=0,divisors_count=0,qd=0,coprime=0,square_hits=0,positive=0,unit=0,third_interval=0,exact=0,distinct=0;
 while(in>>s[0]>>s[1]>>s[2]>>s[3]>>s[4]>>s[5]){
  ++strips;U a=s[0],b=s[2],c=s[4];assert(a<b&&b<c&&*std::max_element(s.begin(),s.end())<=60000);U D=U(cube(b)-cube(a)),E=U(cube(c)-cube(a));
  U lim=9*E/U(cube(Q0+1));if(!lim)continue;F f;factor(b-a,f);factor(b*b+a*b+a*a,f);U prod=1;for(auto [p,e]:f)for(int i=0;i<e;++i)prod*=p;assert(prod==D);
  auto hs=divisors(f,lim);divisors_count+=hs.size();for(U h:hs){assert(D%h==0);U maxq3=9*E/h;for(auto k:qs){if(k.q3>maxq3)break;++qd;if(h%k.p==0)continue;++coprime;
   W dd=W(D/h)*k.q3;if(dd<=W(h)*h)continue;W delta=4*dd-W(h)*h;if(delta%3)continue;delta/=3;if(!square64[U(delta%64)])continue;U r=sqroot(delta);if(W(r)*r!=delta)continue;++square_hits;if(r<=h||(r-h)%2)continue;++positive;
   U x=(r-h)/2,y=x+h;assert(W(y)*y+W(x)*y+W(x)*x==dd);if(x%k.p==0||y%k.p==0)continue;++unit;
   U zres=(k.q3-U((W(x)+y)%k.q3))%k.q3;U z=zres;if(z<=y)z+=((y-z)/k.q3+1)*k.q3;assert(z>y&&(W(x)+y+z)%k.q3==0);
   U l=z-x;if(l>=k.q*60000)continue;++third_interval;
   W ee=W(E)*k.q3;if(ee%l||W(z)*z+W(z)*x+W(x)*x!=ee/l)continue;++exact;
   assert(z%k.p&&l%k.p&&(z-y)%k.p);std::set<U> values{x,y,z};for(U v:s)values.insert(k.q*v);if(values.size()!=9)continue;++distinct;
   for(U v:s){out<<v<<'\t';}out<<k.q<<'\t'<<x<<'\t'<<y<<'\t'<<z<<'\n';out.flush();
  }}
  if(strips%500==0)std::cerr<<"strips "<<strips<<"\n";
 }
 assert(in.eof());std::cout<<"{\"strips\":"<<strips<<",\"Q0\":"<<Q0<<",\"Qmax\":"<<Qmax<<",\"split_prime_powers\":"<<qs.size()<<",\"bounded_divisors\":"<<divisors_count<<",\"q_h_pairs\":"<<qd<<",\"coprime_pairs\":"<<coprime<<",\"square_hits\":"<<square_hits<<",\"positive_pairs\":"<<positive<<",\"unit_pairs\":"<<unit<<",\"third_interval\":"<<third_interval<<",\"exact_hits\":"<<exact<<",\"distinct_hits\":"<<distinct<<",\"complete\":true}\n";
}
