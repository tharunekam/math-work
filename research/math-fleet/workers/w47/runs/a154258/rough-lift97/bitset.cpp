// Independent exact finite-sieve replay. Fixed 2048-bit vectors, exact integer counts.
#include <array>
#include <vector>
#include <algorithm>
#include <set>
#include <iostream>
#include <cstdint>
#include <string>
using namespace std;
using I=__int128_t; using U=uint64_t;
constexpr int W=32;
using Bits=array<U,W>;
vector<int> primes; vector<vector<Bits>> masks; vector<I> shifts;
long long nodes=0,cuts=0,cap; int K; bool interrupted=false; vector<pair<int,int>> path,witness;
int count(const Bits&a){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]);return s;}
int common(const Bits&a,const Bits&b){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
Bits remove(const Bits&a,const Bits&b){Bits r;for(int i=0;i<W;i++)r[i]=a[i]&~b[i];return r;}
bool rec(const Bits&a,int N,uint64_t todo){
 if(++nodes>cap){interrupted=true;return false;}
 if(N<K){witness=path;return false;}
 int loss=0,best=-1,bmax=-1;vector<pair<int,int>> choices;
 for(uint64_t v=todo;v;v&=v-1){int j=__builtin_ctzll(v);int m=0;vector<pair<int,int>> c;for(int r=0;r<primes[j];r++){int x=common(a,masks[j][r]);if(x)c.emplace_back(x,r);m=max(m,x);}loss+=m;if(m>bmax){bmax=m;best=j;choices=move(c);}}
 if(N-loss>=K){++cuts;return true;}
 if(best<0||bmax==0){witness=path;return false;}
 sort(choices.rbegin(),choices.rend());
 for(auto [x,r]:choices){path.emplace_back(primes[best],r);if(!rec(remove(a,masks[best][r]),N-x,todo&~(1ULL<<best)))return false;path.pop_back();}
 return true;
}
int main(int argc,char**argv){int B=stoi(argv[1]),e=stoi(argv[2]);K=stoi(argv[3]);cap=stoll(argv[4]); int exp=argc>5?stoi(argv[5]):18; if(exp<1||exp>24)return 3;I H=1;for(int i=0;i<exp;i++)H*=10;
 vector<I> f{1,2};while(f.back()<H)f.push_back(f.back()+f[f.size()-2]);set<I> s;
 for(I x:f)for(I y:f)if(x<=H&&y<=H/y&&x<=H-y*y&&(x%2||y%2)&&(x+y*y)%2!=e)s.insert(x+y*y);
 shifts.assign(s.begin(),s.end());if(shifts.size()>64*W)return 3;
 for(int p=3;p<=B;p+=2){bool prime=true;for(int d=3;d<=p/d;d+=2)if(p%d==0){prime=false;break;}if(prime){primes.push_back(p);masks.emplace_back(p);for(unsigned i=0;i<shifts.size();i++)masks.back()[int(shifts[i]%p)][i/64]|=1ULL<<(i%64);}}
 if(primes.size()>63)return 3;Bits a{};for(unsigned i=0;i<shifts.size();i++)a[i/64]|=1ULL<<(i%64);
 bool ok=rec(a,shifts.size(),(1ULL<<primes.size())-1);
 auto str=[](I n){string t;do{t+=char('0'+n%10);n/=10;}while(n);reverse(t.begin(),t.end());return t;};
 cout<<"{\"B\":"<<B<<",\"parity\":"<<e<<",\"K\":"<<K<<",\"height_exp\":"<<exp<<",\"shifts\":"<<shifts.size()<<",\"floor\":\""<<str(shifts.back()+3)<<"\",\"nodes\":"<<nodes<<",\"cuts\":"<<cuts<<",\"certified\":"<<(ok?"true":"false")<<",\"interrupted\":"<<(interrupted?"true":"false")<<",\"witness\":[";bool first=true;for(auto [p,r]:witness){if(!first)cout<<',';first=false;cout<<'['<<p<<','<<r<<']';}cout<<"]}\n";
}
