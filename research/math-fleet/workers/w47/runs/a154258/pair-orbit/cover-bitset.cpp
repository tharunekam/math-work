// A154258: exact two-coordinate orbit peel + finite core cover search.
// Build: g++ -O3 -march=native cover-bitset.cpp -o cover
// Replay: ./cover 701 145; ./cover 701 193
// All convolution maxima are counted, without a Cassini shortcut.
// The parity condition uses F_i odd iff 3 does not divide i.
// Bounds are exact rationals and all residue masks are exact bitsets.
// See preceding pair-orbit/README.md for the lifting proof.
#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std; using Z=boost::multiprecision::cpp_int; using U=uint64_t;
Z gcdz(Z a,Z b){while(b!=0){Z r=a%b;a=b;b=r;}return a;}
vector<int> primes(int n){vector<int> r;for(int p=3;p<=n;p+=2){bool ok=true;for(int d=3;d*d<=p;d+=2)if(p%d==0){ok=false;break;}if(ok)r.push_back(p);}return r;}
map<int,vector<int>> cyc; map<pair<int,int>,int> cache;
int peak(int p,int g){auto k=make_pair(p,g);if(cache.count(k))return cache[k];auto &v=cyc[p];int T=v.size(),d=T/g;if(d<=2)return d*d;int m=0;vector<int> bins(p);for(int x=0;x<g;x++)for(int y=0;y<g;y++){fill(bins.begin(),bins.end(),0);for(int i=x;i<T;i+=g)for(int j=y;j<T;j+=g)m=max(m,++bins[(v[i]+v[j]*v[j])%p]);}return cache[k]=m;}
vector<int> peel(vector<int> rem){while(true){set<int> powers;for(int p:rem){int T=cyc[p].size();auto ps=primes(T);ps.insert(ps.begin(),2);for(int q:ps)for(int h=q;T%h==0;h*=q)powers.insert(h);}vector<int> best,keepbest;Z bestn=0,bestd=1;for(int h:powers){vector<int> cut,keep;Z L=6;for(int p:rem){int T=cyc[p].size();if(T%h==0)cut.push_back(p);else{keep.push_back(p);L=L/gcdz(L,T)*T;}}if(cut.empty())continue;Z num=0,den=1;for(int p:cut){int T=cyc[p].size(),g=gcdz(L,T).convert_to<int>(),d=T/g,m=peak(p,g);num=num*d*d+Z(m)*den;den*=d*d;Z z=gcdz(num,den);num/=z;den/=z;}if(num<den&&(best.empty()||cut.back()>best.back())){best=cut;keepbest=keep;bestn=num;bestd=den;}}if(best.empty())break;cout<<"peel "<<bestn<<"/"<<bestd<<":";for(int p:best)cout<<" "<<p;cout<<"\n";rem=keepbest;}return rem;}
using Bits=vector<U>; map<int,vector<Bits>> masks; long long nodes=0; int pc(const Bits&a){int n=0;for(U x:a)n+=__builtin_popcountll(x);return n;}int meet(const Bits&a,const Bits&b){int n=0;for(size_t i=0;i<a.size();i++)n+=__builtin_popcountll(a[i]&b[i]);return n;}
bool search(const Bits&a,const vector<int>&pr){++nodes;int size=pc(a);if(!size)return true;int upper=0,q=-1,high=-1;for(int p:pr){int m=0;for(auto &b:masks[p])m=max(m,meet(a,b));upper+=m;if(m>high)high=m,q=p;}if(upper<size)return false;vector<int> rest;for(int p:pr)if(p!=q)rest.push_back(p);for(auto &b:masks[q]){if(size-meet(a,b)>upper-high)continue;Bits left=a;for(size_t i=0;i<a.size();i++)left[i]&=~b[i];if(search(left,rest))return true;}return false;}
int main(int argc,char**argv){int B=atoi(argv[1]),N=atoi(argv[2]);auto ps=primes(B);for(int p:ps){int a=0,b=1;do{cyc[p].push_back(a);int c=(a+b)%p;a=b;b=c;}while(a!=0||b!=1);}auto core=peel(ps);cout<<"core:";for(int p:core)cout<<" "<<p;cout<<endl;for(int parity=0;parity<2;parity++){vector<pair<int,int>> pairs;for(int s=2;s<=N;s++)for(int t=2;t<=N;t++)if((s%3||t%3)&&((s%3!=0)^(t%3!=0))!=parity)pairs.emplace_back(s,t);int W=(pairs.size()+63)/64;masks.clear();for(int p:core){vector<Bits> bins(p,Bits(W));auto &v=cyc[p];for(size_t i=0;i<pairs.size();i++){auto [s,t]=pairs[i];int x=v[s%v.size()],y=v[t%v.size()];bins[(x+y*y)%p][i/64]|=1ULL<<(i%64);}for(auto &b:bins)if(pc(b))masks[p].push_back(move(b));}Bits active(W,~0ULL);if(pairs.size()%64)active.back()=(1ULL<<(pairs.size()%64))-1;nodes=0;bool cover=search(active,core);cout<<"parity "<<parity<<" pairs "<<pairs.size()<<" nodes "<<nodes<<" cover "<<cover<<endl;}}
/*
Verified outputs (same peeling in both runs):
peel 514/625: 101 151 251 401 601 701
peel 83/529: 137 139 367 461 599 643 691
peel 99/361: 37 113 191 227 229 419 571 607 683
peel 38/12769: 677
peel 199/113569: 673
peel 72/121: 43 89 197 199 263 307 331 373 593 661
peel 40/2209: 563 659
peel 38/11881: 653
peel 4/9: 647
peel 80/10609: 617 619
peel 187/94249: 613
peel 19/49: 97 293 491 587
peel 8847/83521: 67 239 409 577
peel 70/5041: 283 569
peel 38/961: 311 433 557
peel 76/18769: 547
peel 73/17161: 523
peel 8726/28561: 79 103 131 233 337 467 521
peel 66/16129: 509
peel 42/6889: 499
peel 28/3721: 487
peel 152/57121: 479
peel 80/841: 59 173 347 349 463
peel 140/52441: 457
peel 69/1369: 73 149 443
peel 34/5329: 439
peel 36/1849: 257 431
peel 125/39601: 397
peel 120/9409: 193 389
peel 122/32041: 359
peel 20/3481: 353
peel 21/2809: 317
peel 99/24649: 313
peel 36/4489: 269
peel 68/7921: 179
peel 28/1681: 163
peel 55/6241: 157
core: 3 5 7 11 13 17 19 23 29 31 41 47 53 61 71 83 107 109 127 167 181 211 223 241 271 281 379 383 421 449 503 541 631 641
N=145:
parity 0 pairs 9216 nodes 22865 cover 0
parity 1 pairs 9216 nodes 18950 cover 0
N=193:
parity 0 pairs 16384 nodes 15032 cover 0
parity 1 pairs 16384 nodes 13062 cover 0

The 125 odd primes through 701 cannot cover either parity.
Thus any counterexample progression requires a prime >=709, and
using the prior 25-distinct-odd-prime exclusion, its step is >=
817323843218686281574974711229107526815.
This is an exact computational modular exclusion, not a kernel proof
of the root or even a new kernel-checked helper lemma.
*/
