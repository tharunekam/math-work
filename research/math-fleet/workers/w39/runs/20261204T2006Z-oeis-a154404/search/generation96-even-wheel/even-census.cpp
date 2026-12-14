#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <gmpxx.h>
using namespace std;
using U=uint64_t;using W=__uint128_t;
constexpr U lo=2181018628898148ULL,hi=2307211761580027ULL,M=200560490130ULL,center=1ULL<<51;
constexpr int wheelmax=31,latecap=4093;
vector<int> primes(){vector<int> p;for(int q=2;q<=latecap;q++){bool yes=true;for(int r:p){if(r*r>q)break;if(q%r==0){yes=false;break;}}if(yes)p.push_back(q);}return p;}
map<U,int> inventory(bool audit){vector<U> f{0,1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);vector<U> c{1};for(U t=1;c.back()<=2*center;t++){W b;if(audit){b=1;for(U k=1;k<=t;k++){assert(b*(t+k)%k==0);b=b*(t+k)/k;}assert(b%(t+1)==0);b/=t+1;}else{b=W(c.back())*(4*t-2);assert(b%(t+1)==0);b/=t+1;}c.push_back(b);}map<U,int> h;U next=~U(0);int pairs=0;for(unsigned s=2;s<f.size();s++)for(unsigned t=1;t<c.size();t++){U x=f[s]+c[t];if(x+3<=center){h[x]++;pairs++;}else next=min(next,x+2);}assert(h.size()==2134&&pairs==2143&&h.rbegin()->first+latecap+1==lo&&next==hi);for(auto i=h.begin();i!=h.end();){if(i->first%2==0)i=h.erase(i);else ++i;}assert(h.size()==1319);return h;}
U powmod(U a,U e,U n){U x=1;for(a%=n;e;e>>=1,a=W(a)*a%n)if(e&1)x=W(x)*a%n;return x;}
// Jim Sinclair's seven-base deterministic 64-bit set.
bool prime7(U n){assert(n>latecap&&(n&1));U d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(U a:array<U,7>{2,325,9375,28178,450775,9780504,1795265022}){if(a%n==0)continue;U x=powmod(a,d,n);if(x==1||x==n-1)continue;bool good=false;for(int j=1;j<s;j++){x=W(x)*x%n;if(x==n-1){good=true;break;}}if(!good)return false;}return true;}
// Independent GMP modular arithmetic, first thirteen prime bases (Sorenson-Webster bound > 2^81).
bool prime13(U n){assert(n>latecap&&(n&1));U d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}mpz_class N((unsigned long)n),x,a;for(int b:array<int,13>{2,3,5,7,11,13,17,19,23,29,31,37,41}){a=b;mpz_powm_ui(x.get_mpz_t(),a.get_mpz_t(),d,N.get_mpz_t());if(x==1||x==N-1)continue;bool good=false;for(int j=1;j<s;j++){mpz_powm_ui(x.get_mpz_t(),x.get_mpz_t(),2,N.get_mpz_t());if(x==N-1){good=true;break;}}if(!good)return false;}return true;}
struct Row{U n;int score;int count;vector<U> good;};
int main(int argc,char**argv){assert(argc==3);bool audit=string(argv[1])=="audit";assert(audit||string(argv[1])=="primary");auto h=inventory(audit);auto ps=primes();vector<int> early,late,inv;for(int p:ps)if(p<=wheelmax)early.push_back(p);else{late.push_back(p);int a=1;while((M%p)*a%p!=1)++a;assert(a<p);inv.push_back(a);}map<U,int> classes;{ifstream f(argv[2]);U r;int k;while(f>>r>>k){assert(r%2==0&&r<M&&k<=225);assert(classes.emplace(r,k).second);}assert(!classes.empty());}
 U total=0,indexed=0,distinct=0,tests=0;map<int,U> hist,scores;int mincount=10000;vector<U> minima;ofstream out(audit?"even-audit-census.tsv":"even-primary-census.tsv");
 for(auto [r,k]:classes){vector<U> sh;vector<int> w;for(auto [v,weight]:h){bool pass=true;for(int p:early)if(r%p==v%p){pass=false;break;}if(pass){sh.push_back(v);w.push_back(weight);}}assert((int)sh.size()==k);U first=lo+(r+M-lo%M)%M;int L=(hi-first)/M+1;assert(first<=hi&&L>0);
 vector<Row> rows(L);for(int l=0;l<L;l++)rows[l]={first+U(l)*M,0,0,{}};
 if(!audit){for(int i=0;i<k;i++){vector<uint8_t> keep(L,1);for(unsigned j=0;j<late.size();j++){int p=late[j],offset=(sh[i]%p+p-first%p)%p;int start=offset*inv[j]%p;for(int l=start;l<L;l+=p)keep[l]=0;}for(int l=0;l<L;l++)if(keep[l]){auto &row=rows[l];row.score++;if(prime7(row.n-sh[i])){row.count+=w[i];row.good.push_back(sh[i]);}}}}
 else{ // For each actual target residue, intersect precomputed bit masks; no lift congruence or inverse in this path.
   using B=array<U,4>; vector<vector<B>> masks;B full{};for(int i=0;i<k;i++)full[i/64]|=U(1)<<(i%64);for(int p:late){vector<B> b(p,full);for(int i=0;i<k;i++)b[sh[i]%p][i/64]&=~(U(1)<<(i%64));masks.push_back(move(b));}
   for(auto &row:rows){B keep=full;for(unsigned j=0;j<late.size();j++){const B &a=masks[j][row.n%late[j]];for(int b=0;b<4;b++)keep[b]&=a[b];}for(int b=0;b<4;b++){U bits=keep[b];while(bits){int i=b*64+__builtin_ctzll(bits);bits&=bits-1;row.score++;if(prime13(row.n-sh[i])){row.count+=w[i];row.good.push_back(sh[i]);}}}}
 }
 for(auto &row:rows){++total;indexed+=row.count;distinct+=row.good.size();tests+=row.score;++hist[row.count];++scores[row.score];if(row.count<mincount){mincount=row.count;minima.clear();}if(row.count==mincount)minima.push_back(row.n);out<<row.n<<'\t'<<row.score<<'\t'<<row.good.size()<<'\t'<<row.count<<'\t';for(unsigned j=0;j<row.good.size();j++){if(j)out<<',';out<<row.good[j];}out<<'\n';}}
 U expected=0;for(auto [r,k]:classes)expected+=(hi-(lo+(r+M-lo%M)%M))/M+1;assert(total==expected);cerr<<"targets "<<total<<" indexed "<<indexed<<" distinct "<<distinct<<" tests "<<tests<<" min "<<mincount<<" max "<<hist.rbegin()->first<<" zeros "<<hist[0]<<'\n';for(U n:minima)cerr<<"minimum "<<n<<'\n';for(auto [k,v]:hist)cerr<<"hist "<<k<<" "<<v<<'\n';for(auto [k,v]:scores)cerr<<"score "<<k<<" "<<v<<'\n';}
