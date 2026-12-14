// Adapted from W39 generation95 global-audit.cpp (a3704966ef1ebe79a0259c53fef29911e5ac0238).
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;
constexpr U center=1900000000000000ULL,lo=1808757749704855ULL,hi=1999999999999999ULL;
constexpr int K=792;int T;const array<int,11> ps{3,5,7,11,13,17,19,23,29,31,37};using Bits=bitset<K>;
vector<Bits> allowed[11];array<int,11> r{};U leaves=0,pruned=0,nodes=0;map<U,int> sol;
U crt(){U M=2;for(int p:ps)M*=p;U x=M/2;for(unsigned j=0;j<ps.size();j++){U m=M/ps[j];int inv=1;while(m*inv%ps[j]!=1)inv++;x=(x+U(r[j])*m*inv)%M;}return x;}
void scan(Bits S,unsigned j,U mass){nodes++;int n=S.count();if(j==ps.size()){leaves++;if(n<=T)assert(sol.emplace(crt(),n).second);return;}int upper=0;for(unsigned k=j;k<ps.size();k++){int mx=0;for(const auto&A:allowed[k])mx=max(mx,int((S&~A).count()));upper+=mx;}if(n-upper>T){pruned+=mass;return;}for(int a=0;a<ps[j];a++){r[j]=a;scan(S&allowed[j][a],j+1,mass/ps[j]);}}
int main(int argc,char**argv){assert(argc==2);T=stoi(argv[1]);vector<U> f{0,1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);vector<U> c;for(U t=1;;t++){W b=1;for(U k=1;k<=t;k++){assert(b*(t+k)%k==0);b=b*(t+k)/k;}assert(b%(t+1)==0);U v=b/(t+1);c.push_back(v);if(v>2*center)break;}set<U> H,all;unsigned pairs=0;U upper=~U(0);for(unsigned s=2;s<f.size();s++)for(U b:c){U h=f[s]+b;if(h<=center-3){pairs++;all.insert(h);if(h%2==0)H.insert(h);}else upper=min(upper,h+2);}assert(H.size()==K&&all.size()==2107&&pairs==2116&&*all.rbegin()+4094==lo&&hi<=upper);for(unsigned j=0;j<ps.size();j++){allowed[j].resize(ps[j]);for(auto&A:allowed[j])A.set();int i=0;for(U h:H)allowed[j][h%ps[j]].reset(i++);}U total=1;for(int p:ps)total*=p;Bits S;S.set();scan(S,0,total);assert(pruned+leaves==total);cerr<<"classes "<<sol.size()<<" total "<<total<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<"\n";for(auto[n,k]:sol)cout<<n<<'\t'<<k<<'\n';}
