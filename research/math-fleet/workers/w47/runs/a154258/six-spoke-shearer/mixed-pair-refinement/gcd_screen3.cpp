#include <gmp.h>
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <omp.h>
using namespace std;using u64=uint64_t;
int main(int argc,char**argv){int J=argc>1?atoi(argv[1]):10000000;int allowed=argc>2?atoi(argv[2]):255;int V[]={7,11,13,17,19,23,29,31};vector<int> ps;for(int x=2;x<=997;x++){bool ok=true;for(int p:ps)if(x%p==0){ok=false;break;}if(ok)ps.push_back(x);}vector<pair<int,int>> tasks;for(int mask=1;mask<256;mask++)if(__builtin_popcount((unsigned)mask)==3&&!(mask&~allowed))for(int m:{1,3})tasks.emplace_back(mask,m);
vector<string> output(tasks.size());
#pragma omp parallel for schedule(dynamic)
for(int i=0;i<(int)tasks.size();i++){
 auto [mask,m]=tasks[i];u64 D=1,phi=1;for(int j=0;j<8;j++)if(mask>>j&1){D*=V[j];phi*=V[j]-1;}
 u64 h=2*m*D,n=m*D;vector<char> eligible(J+1,1);for(int p:ps){if(h%p==0||p==5)continue;int j=1;while((h*j+1)%p)j++;for(int k=j;k<=J;k+=p)if(h*k+1!=(u64)p)eligible[k]=0;}
 mpz_t L,P,G;mpz_inits(L,P,G,nullptr);mpz_lucnum_ui(L,n);mpz_set_ui(P,1);vector<u64> hits,block;block.reserve(128);u64 tested=0;
 auto flush=[&](){if(block.empty())return;mpz_gcd(G,L,P);if(mpz_cmp_ui(G,1)>0)for(auto p:block)if(mpz_divisible_ui_p(G,p))hits.push_back(p);mpz_set_ui(P,1);block.clear();};
 for(int j=1;j<=J;j++){u64 p=h*j+1;if(!eligible[j]||(p%5!=1&&p%5!=4))continue;tested++;mpz_mul_ui(P,P,p);block.push_back(p);if(block.size()==128)flush();}flush();mpz_clears(L,P,G,nullptr);
 u64 B=(7*phi*(m==1?1:2)+10*(1<<3)*(m==1?1:2))/10;u64 bit=63-__builtin_clzll(h*(J+1)+1);u64 cap=hits.size()+B/bit;ostringstream ss;ss<<mask<<' '<<m<<' '<<J<<' '<<tested<<' '<<B<<' '<<bit<<' '<<cap<<' '<<hits.size();for(auto p:hits)ss<<' '<<p;ss<<'\n';output[i]=ss.str();}
 for(auto&s:output)cout<<s;
}
