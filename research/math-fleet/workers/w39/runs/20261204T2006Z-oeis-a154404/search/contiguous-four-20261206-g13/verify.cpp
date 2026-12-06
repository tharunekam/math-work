// W39 g13: new interval after g12. Two coverage algorithms, separate inventories/sieves.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t; using B=__uint128_t; using Big=boost::multiprecision::cpp_int;
constexpr U LO=50013958643713ULL,N=1ULL<<27,HI=LO+N-1,SH=1ULL<<24;
static_assert(LO%2==1 && N%SH==0);
template<class F>void par(F f){std::thread t[4];for(unsigned i=0;i<4;++i)t[i]=std::thread(f,i);for(auto& a:t)a.join();}
std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto [a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;if(n%2)return {d,c+d};return {c,d};}
Big cat(unsigned t){Big a=1;for(unsigned j=1;j<=t;++j){a*=t+j;assert(a%j==0);a/=j;}assert(a%(t+1)==0);return a/(t+1);}
std::vector<U> inventory(bool direct){std::vector<U> f,c,h;if(direct){for(unsigned s=2;;++s){Big a=fib(s).first;if(a>HI-3)break;f.push_back(a.convert_to<U>());}for(unsigned t=1;;++t){Big a=cat(t);if(a>HI-3)break;c.push_back(a.convert_to<U>());}}else{for(U a=1,b=2;a<=HI-3;){f.push_back(a);U z=a+b;a=b;b=z;}for(U t=1,v=1;v<=HI-3;++t){c.push_back(v);B z=B(v)*2*(2*t+1);assert(z%(t+2)==0);z/=t+2;if(z>HI-3)break;v=z;}}for(U a:f)for(U b:c)if(a+b<=HI-3)h.push_back(a+b);std::sort(h.begin(),h.end());h.erase(std::unique(h.begin(),h.end()),h.end());std::cout<<"f="<<f.size()<<" c="<<c.size()<<" shifts="<<h.size()<<' ';return h;}
std::vector<unsigned> base_primes(bool direct){U root=std::sqrt((long double)HI);while((root+1)*(root+1)<=HI)++root;while(root*root>HI)--root;std::vector<unsigned> p;if(direct){std::vector<unsigned> least(root+1);for(unsigned i=2;i<=root;++i){if(!least[i]){least[i]=i;p.push_back(i);}for(unsigned q:p){if(q>least[i]||U(i)*q>root)break;least[i*q]=q;}}}else{std::vector<bool> mark(root+1,true);for(unsigned i=2;i<=root;++i)if(mark[i]){p.push_back(i);if(U(i)*i<=root)for(U j=U(i)*i;j<=root;j+=i)mark[j]=false;}}assert(p.front()==2);return p;}
U powm(U a,U d,U n){U r=1;for(;d;d>>=1,a=B(a)*a%n)if(d&1)r=B(r)*a%n;return r;}
bool probable(U n,bool direct){if(n<3||n%2==0)return false;for(U q:{3,5,7,11,13,17,19,23,29,31,37})if(n%q==0)return n==q;U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;++k;}const std::vector<U> a=direct?std::vector<U>{2,3,5,7,11,13,17,19,23,29,31,37}:std::vector<U>{2,325,9375,28178,450775,9780504,1795265022};for(U q:a){if(q%n==0)continue;U x=powm(q%n,d,n);if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<k;++j){x=B(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
bool exact(U n,const std::vector<unsigned>& p){if(n<3||n%2==0)return false;for(U q:p){if(q*q>n)break;if(n%q==0)return false;}return true;}
struct R{U miss=0,good=0,low=0;};
int main(int argc,char** argv){assert(argc==2);bool direct=std::string(argv[1])=="direct";assert(direct||std::string(argv[1])=="planes");std::string mode=argv[1];U W=direct?1ULL<<26:1ULL<<27,BL=direct?1ULL<<26:1ULL<<27;auto h=inventory(direct);auto primes=base_primes(direct);std::vector<U> shifts[2];for(U d:h)shifts[d%2].push_back(d);U fast[2];for(unsigned e=0;e<2;++e)fast[e]=std::upper_bound(shifts[e].begin(),shifts[e].end(),W)-shifts[e].begin();std::cout<<"lo="<<LO<<" hi="<<HI<<" N="<<N<<" W="<<W<<" base_primes="<<primes.size()<<" fast0="<<fast[0]<<" fast1="<<fast[1]<<'\n';
 std::ofstream out[4];for(unsigned i=0;i<4;++i)out[i].open(mode+"-fallback-"+std::to_string(i)+".tsv");U miss=0,low=0;
 for(U bi=0;bi<N/BL;++bi){U lo=LO+bi*BL,base=lo-W,sz=(BL+W)/2;assert(base%2&&base>primes.back()&&sz%256==0);std::vector<U> bits;std::vector<unsigned char> table;if(direct)table.assign(sz,1);else bits.assign(sz/64+1,~0ULL);
 par([&](unsigned t){U a=sz*t/4,b=sz*(t+1)/4,from=base+2*a;for(U q:primes){if(q==2)continue;U m;if(direct){U r=from%q;m=from+(r?q-r:0);}else m=(from+q-1)/q*q;if(!(m&1))m+=q;for(U j=(m-base)/2;j<b;j+=q){if(direct)table[j]=0;else bits[j/64]&=~(1ULL<<(j%64));}}});
 auto is_fast=[&](U q){assert(q>=base&&q%2);U i=(q-base)/2;assert(i<sz);return direct?table[i]!=0:((bits[i/64]>>(i%64))&1)!=0;};
 std::vector<R> z(BL/SH);
 auto fallback=[&](U n,unsigned e,unsigned tid,R& r){++r.miss;std::vector<U> ds;for(U d:shifts[e]){if(d>n-3)break;U p=n-d;bool ok=d<=W?is_fast(p):probable(p,direct);if(ok){assert(exact(p,primes));ds.push_back(d);if(ds.size()==4)break;}}out[tid]<<n<<'\t'<<ds.size();for(U d:ds)out[tid]<<'\t'<<d;out[tid]<<'\n';if(ds.size()==4)++r.good;else ++r.low;};
 if(direct){par([&](unsigned t){for(U k=t;k<z.size();k+=4)for(U n=lo+k*SH;n<lo+(k+1)*SH;++n){unsigned e=1-n%2,found=0;for(U i=0;i<fast[e];++i)if(is_fast(n-shifts[e][i])&&++found==4)break;if(found<4)fallback(n,e,t,z[k]);}});}else{
 std::vector<U> cov[2][4];for(auto& e:cov)for(auto& v:e)v.resize(BL/128);
 par([&](unsigned t){for(unsigned e=0;e<2;++e)for(U i=0;i<fast[e];++i){U d=shifts[e][i],st=(lo+e-d-base)/2,q=st/64,r=st%64;assert(base+2*st==lo+e-d);auto& v=cov[e];for(U j=v[0].size()*t/4;j<v[0].size()*(t+1)/4;++j){U x=r?(bits[q+j]>>r)|(bits[q+j+1]<<(64-r)):bits[q+j];v[3][j]|=v[2][j]&x;v[2][j]|=v[1][j]&x;v[1][j]|=v[0][j]&x;v[0][j]|=x;}}});
 par([&](unsigned t){for(U k=t;k<z.size();k+=4)for(unsigned e=0;e<2;++e)for(U j=k*SH/128;j<(k+1)*SH/128;++j){U m=~cov[e][3][j];while(m){unsigned bit=__builtin_ctzll(m);m&=m-1;fallback(lo+2*(64*j+bit)+e,e,t,z[k]);}}});}
 for(U k=0;k<z.size();++k){auto r=z[k];assert(r.miss==r.good+r.low);miss+=r.miss;low+=r.low;std::cout<<bi*z.size()+k<<'\t'<<lo+k*SH<<'\t'<<lo+(k+1)*SH-1<<'\t'<<SH-r.low<<'\t'<<r.miss<<'\t'<<r.good<<'\t'<<r.low<<'\n';}std::cout<<std::flush;
 }
 for(auto& o:out){o.close();assert(o.good());}std::cout<<"four_or_more="<<N-low<<" fallback="<<miss<<" low="<<low<<'\n';return low?2:0;
}
