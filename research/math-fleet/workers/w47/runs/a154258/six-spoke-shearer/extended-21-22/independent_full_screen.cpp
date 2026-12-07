#include <gmp.h>
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
int main(int argc,char**argv){const unsigned long J=stoul(argv[1]);int a,b,m;string n;while(cin>>a>>b>>m>>n){mpz_t N;mpz_init_set_str(N,n.c_str(),10);unsigned long h=2UL*a*b*m,test=0;vector<unsigned long> hits;
// No sieve: every candidate with split congruence is checked, including composites.
for(unsigned long j=1;j<=J;++j){unsigned long p=h*j+1;if(p%5!=1&&p%5!=4)continue;test++;if(mpz_tdiv_ui(N,p)==0)hits.push_back(p);}
cout<<a<<' '<<b<<' '<<m<<' '<<J<<' '<<test<<' '<<hits.size();for(auto p:hits)cout<<' '<<p;cout<<endl;mpz_clear(N);}}
