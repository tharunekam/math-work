// G97: independent binomial inventory, direct target residues, GMP prime bases.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;
constexpr U lo=1808757749704855ULL,hi=1999999999999999ULL,center=1900000000000000ULL,M=7420738134810ULL;
bool prime(U v){assert(v>4093&&(v&1));mpz_class n(v),d=n-1,x,a;unsigned s=0;while(mpz_even_p(d.get_mpz_t())){d/=2;s++;}for(unsigned p:array<unsigned,13>{2,3,5,7,11,13,17,19,23,29,31,37,41}){a=p;mpz_powm(x.get_mpz_t(),a.get_mpz_t(),d.get_mpz_t(),n.get_mpz_t());if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<s;j++){mpz_powm_ui(x.get_mpz_t(),x.get_mpz_t(),2,n.get_mpz_t());if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==2);vector<U> f{0,1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);vector<U> c;for(U t=1;;t++){W b=1;for(U k=1;k<=t;k++){assert(b*(t+k)%k==0);b=b*(t+k)/k;}assert(b%(t+1)==0);U v=b/(t+1);c.push_back(v);if(v>2*center)break;}map<U,int> h;U upper=~U(0);for(unsigned s=2;s<f.size();s++)for(U b:c){U v=f[s]+b;if(v<=center-3)h[v]++;else upper=min(upper,v+2);}assert(h.size()==2107&&h.rbegin()->first+4094==lo&&hi<=upper);unsigned pairs=0;for(auto [v,w]:h)pairs+=w;assert(pairs==2116);vector<int> ps;for(int p=2;p<=4093;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0){ok=false;break;}if(ok)ps.push_back(p);}
 ifstream in(argv[1]);U r,prev=0,total=0,tests=0,indexed=0,distinct=0;int k,classes=0;map<int,U> hist;while(in>>r>>k){assert(r>prev&&r<M&&(r&1));prev=r;classes++;vector<pair<U,int>> early;for(auto [v,w]:h){if(v%2)continue;bool ok=true;for(int p:ps){if(p>37)break;if((r%p)==(v%p)){ok=false;break;}}if(ok)early.push_back({v,w});}assert(early.size()==unsigned(k));U n=r+((lo-r+M-1)/M)*M;for(;n<=hi;n+=M){vector<U> win;int score=0,count=0;for(auto [v,w]:early){U z=n-v;bool ok=true;for(int p:ps){if(p<=37)continue;if(z%p==0){ok=false;break;}}if(!ok)continue;tests++;score++;if(prime(z)){win.push_back(v);count+=w;}}cout<<n<<'\t'<<score<<'\t'<<win.size()<<'\t'<<count<<'\t';for(unsigned i=0;i<win.size();i++){if(i)cout<<',';cout<<win[i];}cout<<'\n';total++;indexed+=count;distinct+=win.size();hist[count]++;}}
 cerr<<"classes "<<classes<<" targets "<<total<<" indexed "<<indexed<<" distinct "<<distinct<<" tests "<<tests<<" min "<<hist.begin()->first<<" max "<<hist.rbegin()->first<<" zero "<<hist[0]<<'\n';for(auto[k,v]:hist)cerr<<"hist "<<k<<' '<<v<<'\n';}
