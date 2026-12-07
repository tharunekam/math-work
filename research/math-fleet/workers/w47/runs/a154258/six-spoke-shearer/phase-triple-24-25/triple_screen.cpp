#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;using u64=uint64_t;
int main(int argc,char**argv){bool raw=argc>1;vector<int> primes;
 for(int i=2;i<=997;++i){bool ok=true;for(int p:primes){if(p*p>i)break;if(i%p==0){ok=false;break;}}if(ok)primes.push_back(i);}
 int a,b,c,m;u64 start,end;string n;while(cin>>a>>b>>c>>m>>start>>end>>n){mpz_class N(n);u64 h=2ULL*a*b*c*m;vector<pair<int,int>> sieves;for(int p:primes)if(h%p){int j=0;while((h*j+1)%p)++j;sieves.emplace_back(p,j);}
 u64 tested=0;vector<u64> hits;const u64 block=1000000;for(u64 lo=start;lo<=end;lo+=block){u64 hi=min(end,lo+block-1);vector<char> ok(hi-lo+1,1);if(!raw)for(auto [p,j]:sieves){u64 first=lo+(j+p-lo%p)%p;for(u64 k=first;k<=hi;k+=p)if(h*k+1!=(u64)p)ok[k-lo]=0;}for(u64 j=lo;j<=hi;j++){if(!ok[j-lo])continue;u64 p=h*j+1;if(p%5!=1&&p%5!=4)continue;tested++;bool hit=raw?mpz_fdiv_ui(N.get_mpz_t(),p)==0:mpz_divisible_ui_p(N.get_mpz_t(),p);if(hit)hits.push_back(p);}}
 cout<<a<<' '<<b<<' '<<c<<' '<<m<<' '<<start<<' '<<end<<' '<<tested<<' '<<hits.size();for(auto p:hits)cout<<' '<<p;cout<<endl;}
}
