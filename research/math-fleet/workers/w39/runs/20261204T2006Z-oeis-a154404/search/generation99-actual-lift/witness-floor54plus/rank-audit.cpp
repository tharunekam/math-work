// Independent G99 low-late-score census: direct target-residue masks over shift coordinates,
// binomial Catalan generation and GMP strong tests with 13 prime bases.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;
constexpr U lo=1808757749704855ULL,hi=1999999999999999ULL,center=1900000000000000ULL,M=7420738134810ULL;
constexpr int K=792;using B=array<U,(K+63)/64>;
bool prime(U v){assert(v>4093&&(v&1));mpz_class n(v),d=n-1,x,a;unsigned s=0;while(mpz_even_p(d.get_mpz_t())){d/=2;s++;}for(unsigned p:array<unsigned,13>{2,3,5,7,11,13,17,19,23,29,31,37,41}){a=p;mpz_powm(x.get_mpz_t(),a.get_mpz_t(),d.get_mpz_t(),n.get_mpz_t());if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<s;j++){mpz_powm_ui(x.get_mpz_t(),x.get_mpz_t(),2,n.get_mpz_t());if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==2);vector<U>f{0,1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);vector<U>c;for(U t=1;;t++){W b=1;for(U k=1;k<=t;k++){assert(b*(t+k)%k==0);b=b*(t+k)/k;}assert(b%(t+1)==0);U v=b/(t+1);c.push_back(v);if(v>2*center)break;}map<U,int> h;U upper=~U(0);for(unsigned s=2;s<f.size();s++)for(U b:c){U v=f[s]+b;if(v<=center-3)h[v]++;else upper=min(upper,v+2);}assert(h.size()==2107&&h.rbegin()->first+4094==lo&&hi<=upper);unsigned pairs=0;vector<pair<U,int>> shifts;for(auto[v,w]:h){pairs+=w;if(v%2==0)shifts.push_back({v,w});}assert(pairs==2116&&shifts.size()==K);
 vector<int> ps;for(int p=3;p<=4093;p+=2){bool ok=true;for(int q=3;q*q<=p;q+=2)if(p%q==0){ok=false;break;}if(ok)ps.push_back(p);}vector<vector<B>> forbidden;for(int p:ps){vector<B> row(p);for(int i=0;i<K;i++)row[shifts[i].first%p][i/64]|=1ULL<<(i%64);forbidden.push_back(move(row));}
 B all{};for(int i=0;i<K;i++)all[i/64]|=1ULL<<(i%64);auto remove=[&](B &b,unsigned j,U n){const B &bad=forbidden[j][n%ps[j]];for(unsigned k=0;k<b.size();k++)b[k]&=~bad[k];};
 ofstream ranked("rank.tsv");ifstream in(argv[1]);U r,prev=0,total=0,tests=0,indexed=0,distinct=0;int k,classes=0;map<int,U> hist,latehist;while(in>>r>>k){assert(r>prev&&r<M&&(r&1)&&k>=121&&k<=123);prev=r;classes++;B early=all;unsigned j=0;for(;ps[j]<=37;j++)remove(early,j,r);int pop=0;for(U w:early)pop+=__builtin_popcountll(w);assert(pop==k);U n=r+((lo-r+M-1)/M)*M;for(;n<=hi;n+=M){B v=early;for(unsigned q=j;q<ps.size();q++)remove(v,q,n);int score=0;for(U w:v)score+=__builtin_popcountll(w);ranked<<n<<'\t'<<k<<'\t'<<score<<'\n';latehist[score]++;if(score<=53)continue;vector<U>win;int count=0;for(unsigned w=0;w<v.size()&&win.size()<4;w++){U b=v[w];while(b&&win.size()<4){unsigned i=w*64+__builtin_ctzll(b);b&=b-1;auto [z,m]=shifts[i];tests++;if(prime(n-z)){win.push_back(z);count+=m;}}}cout<<n<<'\t'<<score<<'\t'<<win.size()<<'\t'<<count<<'\t';for(unsigned i=0;i<win.size();i++){if(i)cout<<',';cout<<win[i];}cout<<'\n';total++;indexed+=count;distinct+=win.size();hist[count]++;}}
 cerr<<"classes "<<classes<<" targets "<<total<<" indexed "<<indexed<<" distinct "<<distinct<<" tests "<<tests<<" min "<<hist.begin()->first<<" max "<<hist.rbegin()->first<<" zero "<<hist[0]<<'\n';for(auto[k,v]:hist)cerr<<"hist "<<k<<' '<<v<<'\n';for(auto[k,v]:latehist)cerr<<"late "<<k<<' '<<v<<'\n';}
