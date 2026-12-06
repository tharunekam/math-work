// W39 fresh high-plateau CRT search, exact registered index convention.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <thread>
#include <vector>
using U=uint64_t; using W=__uint128_t;
constexpr U A=3500000000000000ULL,B=5000000000000000ULL,M=223092870;
constexpr int K=4,LIM=313,BEAM=1024,ODD_PHASES=8,EVEN_PHASES=4;
constexpr std::array<int,9> wheel={2,3,5,7,11,13,17,19,23};
U mul(U a,U b,U m){return W(a)*b%m;}
U power(U a,U d,U m){U v=1;for(;d;d>>=1,a=mul(a,a,m))if(d&1)v=mul(v,a,m);return v;}
bool prime(U n){if(n<3||!(n&1))return false;U d=n-1;int e=0;while(!(d&1)){d>>=1;++e;}for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(a%n==0)continue;U v=power(a%n,d,n);if(v==1||v==n-1)continue;bool ok=false;for(int i=1;i<e;i++){v=mul(v,v,n);if(v==n-1){ok=true;break;}}if(!ok)return false;}return true;}
struct Data{std::vector<U> h;std::vector<int> multiplicity;U lo,hi;std::set<U> excluded;};
Data inputs(){std::vector<U> f={0,1},c={1};while(f.back()<=B)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=B;++t){W v=W(c.back())*(4*t+2);assert(v%(t+2)==0);c.push_back(U(v/(t+2)));}std::map<U,int> h;for(size_t s=2;s<f.size();++s)for(size_t t=1;t<c.size();++t)if(f[s]+c[t]+3<=B)++h[f[s]+c[t]];
// Choose widest activation-free gap; reserve 314 above previous shift to avoid prime equality.
U start=A,end=A-1,previous=A;for(auto [x,m]:h){if(x+3<A)continue;U z=x+3;if(z>previous&&z-previous>end-start+1){start=previous;end=z-1;}previous=z;}if(B-previous+1>end-start+1){start=previous;end=B;}start+=LIM+1;assert(start<=end);
Data d;d.lo=start;d.hi=end;for(auto [x,m]:h)if(x+3<=end){assert(x+3<=start);d.h.push_back(x);d.multiplicity.push_back(m);}assert(d.lo>d.h.back()+LIM);
// The earlier structured F_m+C_j grid has m=68..114 and j=0..12; exclude it explicitly.
for(size_t s=68;s<f.size()&&s<=114;s++)for(size_t t=0;t<=12;t++){U n=f[s]+(t?c[t]:0);if(start<=n&&n<=end)d.excluded.insert(n);}
return d;}
struct State{U r;std::vector<unsigned> ids;};
std::vector<State> rank(const Data&d,int parity,int keep){std::vector<State> cur(1);cur[0].r=0;for(unsigned i=0;i<d.h.size();i++)cur[0].ids.push_back(i);U m=1;for(int q:wheel){struct Candidate{unsigned count,old,k;U r;};std::vector<Candidate> v;for(unsigned i=0;i<cur.size();i++){auto&s=cur[i];std::vector<unsigned> counts(q);for(auto id:s.ids)++counts[d.h[id]%q];for(int k=0;k<q;k++){U r=s.r+U(k)*m;if(q==2&&int(r%2)!=parity)continue;v.push_back({unsigned(s.ids.size()-counts[r%q]),i,unsigned(k),r});}}std::sort(v.begin(),v.end(),[](auto&a,auto&b){return std::pair(a.count,a.r)<std::pair(b.count,b.r);});if(v.size()>BEAM)v.resize(BEAM);std::vector<State> next;for(auto x:v){State s{x.r,{}};for(auto id:cur[x.old].ids)if(d.h[id]%q!=s.r%q)s.ids.push_back(id);assert(s.ids.size()==x.count);next.push_back(std::move(s));}cur=std::move(next);m*=q;}assert(m==M);cur.resize(keep);return cur;}
struct Sieve{unsigned p,k;std::vector<std::vector<U>> good;};
void run(const Data&d,const State&s,unsigned phase){U first=d.lo+(s.r+M-d.lo%M)%M,N=(d.hi-first)/M+1;unsigned nw=(s.ids.size()+63)/64;std::vector<U> init(nw,~U(0));if(s.ids.size()%64)init.back()=(U(1)<<(s.ids.size()%64))-1;std::vector<Sieve> sieve;for(unsigned q=29;q<=LIM;q++){bool is=true;for(unsigned p=2;p*p<=q;p++)if(q%p==0){is=false;break;}if(!is)continue;Sieve t{q,0,std::vector<std::vector<U>>(q,init)};for(unsigned k=0;k<q;k++)for(unsigned i=0;i<s.ids.size();i++)if((first+U(k)*M-d.h[s.ids[i]])%q==0)t.good[k][i/64]&=~(U(1)<<(i%64));sieve.push_back(std::move(t));}
std::string tag="phase"+std::to_string(phase);std::ofstream out(tag+".u16",std::ios::binary),low(tag+".low.tsv"),summary(tag+".summary");std::array<U,K+1> hist{};U tests=0,skipped=0;std::vector<U> mask(nw);
for(U k=0,n=first;k<N;k++,n+=M){mask=init;for(auto&t:sieve){for(unsigned i=0;i<nw;i++)mask[i]&=t.good[t.k][i];if(++t.k==t.p)t.k=0;}if(d.excluded.count(n)){++skipped;continue;}std::array<unsigned,K> found;found.fill(65535);unsigned count=0,registered=0;for(unsigned w=0;w<nw&&count<K;w++){U b=mask[w];while(b&&count<K){unsigned i=w*64+__builtin_ctzll(b);b&=b-1;unsigned id=s.ids[i];++tests;if(prime(n-d.h[id])){found[count++]=id;registered+=d.multiplicity[id];}}}++hist[count];for(unsigned id:found){out.put(char(id&255));out.put(char(id>>8));}if(count<K){low<<n<<'\t'<<count<<'\t'<<registered;for(unsigned i=0;i<count;i++)low<<'\t'<<d.h[found[i]];low<<'\n';}}
summary<<phase<<' '<<s.r<<' '<<first<<' '<<first+(N-1)*M<<' '<<N<<' '<<skipped<<' '<<s.ids.size()<<' '<<tests;for(U n:hist)summary<<' '<<n;summary<<'\n';assert(out&&low&&summary);}
int main(){auto d=inputs();std::ofstream meta("inputs.txt");meta<<d.lo<<' '<<d.hi<<' '<<M<<' '<<d.h.size()<<' '<<d.excluded.size()<<'\n';for(U n:d.excluded)meta<<n<<' ';meta<<'\n';auto p=rank(d,1,ODD_PHASES),q=rank(d,0,EVEN_PHASES);p.insert(p.end(),q.begin(),q.end());for(auto&s:p){unsigned count=0;for(U h:d.h)if(std::gcd((s.r+M-h%M)%M,M)==1)++count;assert(count==s.ids.size());meta<<s.r<<' '<<s.ids.size()<<'\n';}meta.close();for(unsigned i=0;i<p.size();i+=4){std::vector<std::thread> jobs;for(unsigned j=i;j<std::min(i+4,unsigned(p.size()));j++)jobs.emplace_back(run,std::cref(d),std::cref(p[j]),j);for(auto&t:jobs)t.join();}for(unsigned i=0;i<p.size();i++){std::ifstream f("phase"+std::to_string(i)+".summary");std::cout<<f.rdbuf();}}
