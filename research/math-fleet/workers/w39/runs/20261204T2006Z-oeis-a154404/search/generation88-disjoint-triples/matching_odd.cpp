#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <vector>
using U=uint64_t; using W=__uint128_t;
// Exact odd-only segmented sieve, adapted from generation87 allrows.cpp.
U power(U a,U e,U n){U r=1;for(;e;e>>=1,a=W(a)*a%n)if(e&1)r=W(r)*a%n;return r;}
bool prime(U n){assert(n<341550071728321ULL);if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1,k=0;while(!(d&1)){d>>=1;++k;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(U j=1;j<k;++j){x=W(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
struct Edge{unsigned t,s;U h;};
// Enumerate row choices, pruning by remaining rows; distinct shift iff distinct prime.
bool feasible(const std::vector<std::vector<Edge>>& rows,size_t i,unsigned need,W usedF,std::vector<U>& usedH){if(!need)return true;if(rows.size()-i<need)return false;for(auto e:rows[i])if(!(usedF&(W(1)<<e.s))&&std::find(usedH.begin(),usedH.end(),e.h)==usedH.end()){usedH.push_back(e.h);bool ok=feasible(rows,i+1,need-1,usedF|(W(1)<<e.s),usedH);usedH.pop_back();if(ok)return true;}return feasible(rows,i+1,need,usedF,usedH);}
unsigned capmatch(const std::vector<Edge>& e,unsigned K){std::vector<std::vector<Edge>> rows(64);for(auto x:e)rows[x.t].push_back(x);rows.erase(std::remove_if(rows.begin(),rows.end(),[](auto& v){return v.empty();}),rows.end());std::sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.size()<b.size();});std::vector<U> h;for(unsigned k=std::min<unsigned>(K,rows.size());k;k--)if(feasible(rows,0,k,0,h))return k;return 0;}
int main(int argc,char**argv){assert(argc==6);U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),K=std::stoull(argv[4]),hi=lo+N-1;assert(N%128==0&&lo>H+3&&hi<341550071728321ULL&&K>=1&&K<=16);
std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));assert(f.size()<128&&c.size()<32);U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<unsigned> lp(root+1),ps;for(unsigned i=2;i<=root;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>root)break;lp[p*i]=p;}}
U last=c.size()-2;assert(lo>c[last]+H+3);std::vector<U> fm(N);std::vector<uint32_t> cm(N);std::vector<uint8_t> ct(N);std::vector<uint16_t> cert(N*K);std::set<U> shifts;U prefix=0,allpairs=0;for(U t=1;t<=last;++t)for(U s=2;s<f.size()&&f[s]+c[t]+3<=hi;++s)++allpairs;
for(U a=1;a<=last;){U b=a;while(b<last&&c[b+1]-c[a]<=H)++b;U left=(lo-c[b]-H)|1,M=(hi-c[a]-left)/2+1;std::vector<U> bits((M+63)/64+2,~0ULL);for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);if(v>hi-c[a])continue;for(U j=(v-left)/2;j<M;j+=p)bits[j/64]&=~(1ULL<<(j%64));}
for(U t=a;t<=b;++t)for(U s=2;s<f.size()&&f[s]<=H;++s){U h=f[s]+c[t];if(!shifts.insert(h).second)continue;++prefix;assert(s<64);U start=lo+(!((lo-h)&1)),off=(start-h-left)/2,q=off/64,r=off%64;U fb=1ULL<<s;uint32_t cb=uint32_t(1)<<t;for(U j=0;j<N/128;++j){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);while(x){unsigned k=__builtin_ctzll(x);U i=start-lo+2*(64*j+k);x&=x-1;if(ct[i]>=K||(fm[i]&fb)||(cm[i]&cb))continue;cert[i*K+ct[i]++]=uint16_t(128*t+s);fm[i]|=fb;cm[i]|=cb;}}}a=b+1;}
std::ofstream out(argv[5],std::ios::binary);assert(out);out.write(reinterpret_cast<const char*>(cert.data()),cert.size()*sizeof(uint16_t));out.close();assert(out);
std::vector<U> hist(K+1),fullhist(K+1);U candidates=0,tests=0,occ=0;for(U i=0;i<N;++i){++hist[ct[i]];if(ct[i]==K){++fullhist[K];continue;}++candidates;U n=lo+i;std::vector<Edge> e;for(U t=1;t<=last;++t)for(U s=2;s<f.size();++s){U h=f[s]+c[t];if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime(p))e.push_back({unsigned(t),unsigned(s),h});}unsigned k=capmatch(e,K);assert(k>=ct[i]);++fullhist[k];occ+=e.size();std::cout<<"candidate "<<n<<" "<<unsigned(ct[i])<<" "<<k<<" "<<e.size();for(auto x:e)std::cout<<" "<<x.t<<":"<<x.s;std::cout<<"\n";}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<K<<" "<<allpairs<<" "<<prefix<<" "<<ps.size()<<" "<<candidates<<" "<<tests<<" "<<occ;for(auto x:hist)std::cout<<" "<<x;for(auto x:fullhist)std::cout<<" "<<x;std::cout<<"\n";return fullhist[0]?3:0;}
