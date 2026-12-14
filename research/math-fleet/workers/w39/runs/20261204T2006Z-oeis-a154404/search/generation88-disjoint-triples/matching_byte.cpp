#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using U=uint64_t;using W=__uint128_t;
// Independent full byte Eratosthenes, scatter prime offsets, binomial Catalans.
U power(U a,U b,U m){U v=1;a%=m;while(b){if(b%2)v=W(v)*a%m;b/=2;a=W(a)*a%m;}return v;}
bool prime(U n){if(n<2)return false;for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;int k=0;while(d%2==0){d/=2;++k;}for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){U x=power(a,d,n);if(x==1)continue;int j=0;while(x!=n-1&&j<k-1){x=W(x)*x%n;++j;}if(x!=n-1)return false;}return true;}
struct Edge{unsigned t,s;U h;};
// Maximum bipartite matching, recursively forbid one edge from any collision.
// Every valid matching omits at least one of the two equal-shift edges.
bool augment(unsigned t,const std::vector<Edge>&e,const std::vector<std::vector<unsigned>>&adj,const std::vector<bool>& ban,std::vector<int>& match,std::vector<bool>& seen){for(unsigned j:adj[t]){if(ban[j])continue;unsigned s=e[j].s;if(seen[s])continue;seen[s]=true;if(match[s]<0||augment(e[match[s]].t,e,adj,ban,match,seen)){match[s]=j;return true;}}return false;}
bool feasible(const std::vector<Edge>&e,const std::vector<std::vector<unsigned>>&adj,std::vector<bool>&ban,unsigned K){std::vector<int> match(128,-1);unsigned k=0;for(unsigned t=1;t<adj.size();++t){std::vector<bool> seen(128);if(augment(t,e,adj,ban,match,seen))++k;}if(k<K)return false;std::vector<unsigned> chosen;std::set<U> hh;int x=-1,y=-1;for(int j:match)if(j>=0){if(!hh.insert(e[j].h).second&&x<0){for(auto i:chosen)if(e[i].h==e[j].h){x=i;y=j;break;}}chosen.push_back(j);}if(hh.size()>=K)return true;assert(x>=0&&y>=0);ban[x]=true;bool ok=feasible(e,adj,ban,K);ban[x]=false;if(ok)return true;ban[y]=true;ok=feasible(e,adj,ban,K);ban[y]=false;return ok;}
unsigned capmatch(const std::vector<Edge>&e,unsigned K){std::vector<std::vector<unsigned>> adj(32);for(unsigned j=0;j<e.size();++j)adj[e[j].t].push_back(j);std::vector<bool> ban(e.size());for(unsigned k=K;k;k--)if(feasible(e,adj,ban,k))return k;return 0;}
int main(int argc,char**argv){assert(argc==6);U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),K=std::stoull(argv[4]),hi=lo+N-1;assert(lo>H+3&&hi<341550071728321ULL&&N+3*H<UINT32_MAX&&K>=1&&K<=16);
std::vector<U> f{1,2},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=1;t<100;++t){W bin=1;for(U i=1;i<=t;++i)bin=bin*(t+i)/i;W a=bin/(t+1);if(a>hi)break;c.push_back(a);}assert(c.size()<32);U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<uint8_t> base(root+1,1);base[0]=base[1]=0;for(U p=2;p*p<=root;++p)if(base[p])for(U j=p*p;j<=root;j+=p)base[j]=0;std::vector<U> ps;for(U p=2;p<=root;++p)if(base[p])ps.push_back(p);
assert(lo>c.back()+H+3);std::vector<U> fm(N);std::vector<uint32_t> cm(N);std::vector<uint8_t> ct(N);std::vector<uint16_t> cert(N*K);std::set<U> shifts;U prefix=0,allpairs=0;for(U x:c)for(U y:f)if(x+y+3<=hi)++allpairs;
for(U a=0;a<c.size();){U b=a;while(b+1<c.size()&&c[b+1]-c[a]<=2*H)++b;U left=lo-c[b]-H,M=hi-c[a]-left+1;assert(M<UINT32_MAX);std::vector<uint8_t> seg(M,1);for(U p:ps){U v=std::max(p*p,left+(p-left%p)%p);if(v>=left+M)continue;for(U j=v-left;j<M;j+=p)seg[j]=0;}std::vector<uint32_t> pp;for(U i=0;i<M;++i)if(seg[i])pp.push_back(i);
for(U t=a;t<=b;++t)for(U s=0;s<f.size()&&f[s]<=H;++s){U h=f[s]+c[t];if(!shifts.insert(h).second)continue;++prefix;U v=lo-h-left,w=v+N;U fb=1ULL<<(s+2);uint32_t cb=uint32_t(1)<<(t+1);auto it=std::lower_bound(pp.begin(),pp.end(),v),end=std::lower_bound(it,pp.end(),w);for(;it!=end;++it){U i=*it-v;if(ct[i]>=K||(fm[i]&fb)||(cm[i]&cb))continue;cert[i*K+ct[i]++]=uint16_t(128*(t+1)+s+2);fm[i]|=fb;cm[i]|=cb;}}a=b+1;}
std::ofstream out(argv[5],std::ios::binary);assert(out);out.write(reinterpret_cast<const char*>(cert.data()),cert.size()*sizeof(uint16_t));out.close();assert(out);
std::vector<U> hist(K+1),fullhist(K+1);U candidates=0,tests=0,occ=0;for(U i=0;i<N;++i){++hist[ct[i]];if(ct[i]==K){++fullhist[K];continue;}++candidates;U n=lo+i;std::vector<Edge> e;for(U t=0;t<c.size();++t)for(U s=0;s<f.size();++s){U h=f[s]+c[t];if(h+3>n)break;U p=n-h;if(p%2==0)continue;++tests;if(prime(p))e.push_back({unsigned(t+1),unsigned(s+2),h});}unsigned k=capmatch(e,K);assert(k>=ct[i]);++fullhist[k];occ+=e.size();std::cout<<"candidate "<<n<<" "<<unsigned(ct[i])<<" "<<k<<" "<<e.size();for(auto x:e)std::cout<<" "<<x.t<<":"<<x.s;std::cout<<"\n";}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<K<<" "<<allpairs<<" "<<prefix<<" "<<ps.size()<<" "<<candidates<<" "<<tests<<" "<<occ;for(auto x:hist)std::cout<<" "<<x;for(auto x:fullhist)std::cout<<" "<<x;std::cout<<"\n";return fullhist[0]?3:0;}
