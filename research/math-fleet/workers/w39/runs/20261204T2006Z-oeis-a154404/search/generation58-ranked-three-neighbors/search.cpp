// W39 generation 58: rank all exact-three-coordinate CRT perturbations of three
// kernel-checked low-count seeds; exhaustively verify selected classes in new band.
// Inventory, primality and sieve modes adapted from g57 (17424c6c0b95e5ca688d7653cb2b428b7bc6b468).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t;using B=__uint128_t;using Big=boost::multiprecision::cpp_int;
constexpr U A=1250000000000001ULL,Z=1279999999999999ULL,M=7420738134810ULL;
constexpr unsigned P=1021,SHARDS=8,KEEP=32768;
const std::vector<U> seeds={166783506456973ULL,436077899932483ULL,923076444540835ULL};
std::vector<unsigned> primes(bool audit){std::vector<unsigned> ps;if(audit){std::vector<bool>s(P+1,true);s[0]=s[1]=false;for(unsigned p=2;p*p<=P;p++)if(s[p])for(unsigned j=p*p;j<=P;j+=p)s[j]=false;for(unsigned p=2;p<=P;p++)if(s[p])ps.push_back(p);}else for(unsigned p=2;p<=P;p++){bool good=true;for(unsigned q:ps){if(q*q>p)break;if(p%q==0){good=false;break;}}if(good)ps.push_back(p);}return ps;}
std::pair<Big,Big> fib(unsigned n){if(!n)return {0,1};auto[a,b]=fib(n/2);Big c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<Big,Big>{d,c+d}:std::pair<Big,Big>{c,d};}
std::map<U,unsigned> shifts(bool audit){std::vector<U>f,c;if(audit){for(unsigned s=2;;s++){Big x=fib(s).first;if(x>Z)break;f.push_back(x.convert_to<U>());}for(unsigned t=1;;t++){Big x=1;for(unsigned j=1;j<=t;j++){x*=t+j;assert(x%j==0);x/=j;}assert(x%(t+1)==0);x/=t+1;if(x>Z)break;c.push_back(x.convert_to<U>());}}else{f={1,2};c={1};while(B(f.back())+f[f.size()-2]<=Z)f.push_back(f.back()+f[f.size()-2]);for(U t=1;;t++){B x=B(c.back())*(4*t+2)/(t+2);if(x>Z)break;c.push_back(U(x));}}std::map<U,unsigned> h;for(U x:f)for(U y:c)if(B(x)+y+3<=Z)h[x+y]++;return h;}
U mul(U x,U y,U n){return B(x)*y%n;}
bool prime(U n,bool audit){assert(n>2&&n%2);U d=n-1;unsigned s=0;while(!(d%2)){d/=2;s++;}const std::vector<U> bases=audit?std::vector<U>{2,3,5,7,11,13,17,19,23,29,31,37}:std::vector<U>{2,325,9375,28178,450775,9780504,1795265022};for(U a:bases){a%=n;if(!a)continue;U x=1;if(audit){for(int j=63-__builtin_clzll(d);j>=0;j--){x=mul(x,x,n);if((d>>j)&1)x=mul(x,a,n);}}else{for(U k=d;k;k>>=1,a=mul(a,a,n))if(k&1)x=mul(x,a,n);}if(x==1||x==n-1)continue;bool ok=false;for(unsigned j=1;j<s;j++){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
using Rank=std::pair<unsigned,U>;
std::vector<Rank> rank(bool audit,const std::vector<unsigned>&ps,const std::vector<U>&v){
 std::vector<unsigned> q;U m=1;for(unsigned p:ps)if(p<=37){q.push_back(p);m*=p;}assert(m==M&&q[0]==2);
 const unsigned H=v.size(),L=(H+63)/64;std::vector<U> coeff;
 for(U p:q){U k=M/p,iv=1;while((k%p)*iv%p!=1)iv++;coeff.push_back(k*iv);}
 std::vector<std::vector<std::vector<U>>> mask;
 if(audit)for(unsigned p:q){std::vector<std::vector<U>> a(p,std::vector<U>(L));for(unsigned i=0;i<H;i++)for(unsigned j=0;j<p;j++)if(v[i]%p!=j)a[j][i/64]|=U(1)<<(i%64);mask.push_back(std::move(a));}
 std::vector<Rank> all;U raw=0;
 for(U seed:seeds){std::vector<unsigned> s;for(unsigned p:q)s.push_back(seed%p);assert(s[0]==1);
 for(unsigned i=1;i<q.size();i++)for(unsigned j=i+1;j<q.size();j++)for(unsigned k=j+1;k<q.size();k++){
  unsigned a=q[i],b=q[j],c=q[k];std::vector<U> fixed(L,~U(0));std::vector<unsigned> X(a),Y(b),Zz(c),XY(a*b),XZ(a*c),YZ(b*c),XYZ(a*b*c);unsigned total=0;
  U fixedCRT=0;
  if(audit){for(unsigned l=0;l<q.size();l++)if(l!=i&&l!=j&&l!=k){fixedCRT=(fixedCRT+s[l]*coeff[l])%M;for(unsigned t=0;t<L;t++)fixed[t]&=mask[l][s[l]][t];}}
  else for(U sh:v){bool ok=true;for(unsigned l=0;l<q.size();l++)if(l!=i&&l!=j&&l!=k&&sh%q[l]==s[l]){ok=false;break;}if(!ok)continue;unsigned x=sh%a,y=sh%b,z=sh%c;total++;X[x]++;Y[y]++;Zz[z]++;XY[x*b+y]++;XZ[x*c+z]++;YZ[y*c+z]++;XYZ[(x*b+y)*c+z]++;}
  for(unsigned x=0;x<a;x++)if(x!=s[i])for(unsigned y=0;y<b;y++)if(y!=s[j])for(unsigned z=0;z<c;z++)if(z!=s[k]){
   unsigned score=0;U r=0;
   if(audit){r=(fixedCRT+x*coeff[i]+y*coeff[j]+z*coeff[k])%M;for(unsigned t=0;t<L;t++)score+=__builtin_popcountll(fixed[t]&mask[i][x][t]&mask[j][y][t]&mask[k][z][t]);}
   else{r=U((B(seed%M)+B((x+a-s[i])%a)*coeff[i]+B((y+b-s[j])%b)*coeff[j]+B((z+c-s[k])%c)*coeff[k])%M);int val=int(total)-int(X[x])-int(Y[y])-int(Zz[z])+int(XY[x*b+y])+int(XZ[x*c+z])+int(YZ[y*c+z])-int(XYZ[(x*b+y)*c+z]);assert(val>=0);score=unsigned(val);}
   assert(r%2&&r%a==x&&r%b==y&&r%c==z);all.emplace_back(score,r);raw++;
  }
 }}
 std::sort(all.begin(),all.end());all.erase(std::unique(all.begin(),all.end()),all.end());std::cout<<"raw="<<raw<<" unique="<<all.size()<<" shifts="<<H<<" best="<<all.front().first<<" cutoff="<<all.at(KEEP-1).first<<'\n';
 // Same residue must have same score, so sorting by score then residue deduplicates all repeats.
 assert(all.size()>=KEEP);all.resize(KEEP);return all;
}
int main(int argc,char**argv){assert(argc==3);bool audit=std::string(argv[1])=="audit";assert(audit||std::string(argv[1])=="primary");auto ps=primes(audit);auto h=shifts(audit);std::vector<U>v;for(auto [x,m]:h)v.push_back(x);unsigned H=v.size(),L=(H+63)/64;
 if(std::string(argv[2])=="rank"){auto selected=rank(audit,ps,v);std::ofstream f(std::string(argv[1])+"-classes.tsv");for(auto [score,r]:selected)f<<score<<'\t'<<r<<'\n';assert(f.good());return 0;}
 unsigned shard=std::stoul(argv[2]);assert(shard<SHARDS);std::vector<U>cls;std::ifstream f(std::string(argv[1])+"-classes.tsv");unsigned score;U r;while(f>>score>>r)cls.push_back(r);assert(cls.size()==KEEP);std::sort(cls.begin(),cls.end());assert(std::adjacent_find(cls.begin(),cls.end())==cls.end());
 std::vector<std::vector<std::vector<unsigned>>> buckets;std::vector<std::vector<std::vector<U>>> masks;for(unsigned p:ps){if(audit){std::vector<std::vector<U>>z(p,std::vector<U>(L,~U(0)));for(unsigned i=0;i<H;i++)z[v[i]%p][i/64]&=~(U(1)<<(i%64));masks.push_back(std::move(z));}else{std::vector<std::vector<unsigned>>z(p);for(unsigned i=0;i<H;i++)z[v[i]%p].push_back(i);buckets.push_back(std::move(z));}}
 std::ofstream out(std::string(argv[1])+"-"+argv[2]+".tsv");U count=0,tests=0,witnesses=0,triples=0;unsigned minimum=999;std::vector<U>mins;std::map<unsigned,U>hist;
 for(unsigned k=cls.size()*shard/SHARDS;k<cls.size()*(shard+1)/SHARDS;k++){U n=A+(cls[k]+M-A%M)%M;for(;n<=Z;n+=M){unsigned eligible=std::upper_bound(v.begin(),v.end(),n-3)-v.begin();std::vector<U>w;unsigned indexed=0;
 if(audit){std::vector<U>z(L,~U(0));for(unsigned j=0;j<ps.size();j++){const auto&m=masks[j][n%ps[j]];for(unsigned i=0;i<L;i++)z[i]&=m[i];}for(unsigned i=0;i<eligible;i++)if((z[i/64]>>(i%64))&1){tests++;if(prime(n-v[i],true))w.push_back(v[i]);}for(unsigned p:ps)if(p!=2&&h.count(n-p))w.push_back(n-p);std::sort(w.begin(),w.end());assert(std::adjacent_find(w.begin(),w.end())==w.end());}
 else{std::vector<uint8_t>blocked(eligible);for(unsigned j=0;j<ps.size();j++)for(unsigned i:buckets[j][n%ps[j]])if(i<eligible&&n-v[i]!=ps[j])blocked[i]=1;for(unsigned i=0;i<eligible;i++)if(!blocked[i]){tests++;if(prime(n-v[i],false))w.push_back(v[i]);}}
 for(U x:w)indexed+=h.at(x);out<<n<<'\t'<<w.size()<<'\t'<<indexed;for(U x:w)out<<'\t'<<x;out<<'\n';count++;witnesses+=w.size();triples+=indexed;hist[indexed]++;if(indexed<minimum){minimum=indexed;mins.clear();}if(indexed==minimum)mins.push_back(n);}}
 out.close();assert(out.good());std::cout<<"mode="<<argv[1]<<" shard="<<shard<<" classes="<<cls.size()<<" shifts="<<H<<" targets="<<count<<" tests="<<tests<<" witnesses="<<witnesses<<" triples="<<triples<<" min_indexed="<<minimum<<"\nhistogram";for(auto[k,v]:hist)std::cout<<' '<<k<<':'<<v;std::cout<<"\nminimizers";for(U n:mins)std::cout<<' '<<n;std::cout<<'\n';
}
