#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using U=uint64_t;using W=__uint128_t;
int main(int argc,char**argv){assert(argc>=2);U hi=0;for(int a=1;a<argc;++a)hi=std::max(hi,U(std::stoull(argv[a])));U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;
// Independent odd trial-prime table, then exact trial division of every eligible odd residual.
std::vector<bool> sieve(root+1,true);sieve[0]=sieve[1]=false;for(U p=2;p*p<=root;++p)if(sieve[p])for(U j=p*p;j<=root;j+=p)sieve[j]=false;std::vector<U> ps;for(U p=3;p<=root;p+=2)if(sieve[p])ps.push_back(p);
std::vector<U> f{0,1,1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);std::vector<U> c{1};for(U t=1;t<64;++t){W v=1;for(U i=1;i<=t;++i)v=v*(t+i)/i;v/=t+1;if(v>hi)break;c.push_back(U(v));}
U totalpairs=0,totaltrials=0,totaledges=0,totalsubsets=0;for(int a=1;a<argc;++a){U n=std::stoull(argv[a]),pairs=0,trials=0;std::vector<std::tuple<unsigned,unsigned,U>> e;for(unsigned t=1;t<c.size();++t)for(unsigned s=2;s<f.size()&&f[s]+c[t]+3<=n;++s){++pairs;U r=n-c[t]-f[s];if(!(r&1))continue;bool prime=true;for(U p:ps){if(p*p>r)break;++trials;if(r%p==0){prime=false;break;}}if(prime)e.emplace_back(t,s,r);}assert(e.size()<25);unsigned best=0;U subsets=U(1)<<e.size(),bestmask=0;for(U mask=0;mask<subsets;++mask){unsigned k=__builtin_popcountll(mask);if(k<=best)continue;U usedt=0;W useds=0;std::set<U> usedp;bool ok=true;for(unsigned j=0;j<e.size();++j)if((mask>>j)&1){auto[t,s,p]=e[j];if((usedt&(U(1)<<t))||(useds&(W(1)<<s))||!usedp.insert(p).second){ok=false;break;}usedt|=U(1)<<t;useds|=W(1)<<s;}if(ok){best=k;bestmask=mask;}}std::cout<<"target "<<n<<" pairs "<<pairs<<" divisions "<<trials<<" edges "<<e.size()<<" subsets "<<subsets<<" maximum "<<best<<"\n";for(unsigned j=0;j<e.size();++j){auto[t,s,p]=e[j];std::cout<<"edge "<<t<<" "<<s<<" "<<p<<" "<<((bestmask>>j)&1)<<"\n";}totalpairs+=pairs;totaltrials+=trials;totaledges+=e.size();totalsubsets+=subsets;}
std::cout<<"summary "<<argc-1<<" "<<totalpairs<<" "<<totaltrials<<" "<<totaledges<<" "<<totalsubsets<<"\n";
}
