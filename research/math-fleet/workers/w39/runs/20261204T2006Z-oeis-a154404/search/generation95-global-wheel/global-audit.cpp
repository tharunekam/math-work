#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;const U center=U(1)<<51;constexpr int K=815,T=125;const array<int,10> ps{3,5,7,11,13,17,19,23,29,31};using Bits=bitset<K>;
vector<Bits> allowed[10];array<int,10> r{};U leaves=0,pruned=0,nodes=0;map<U,int> solutions;
// CRT via explicit additive idempotents rather than iterative digits.
U crt(){U M=2;for(int p:ps)M*=p;U x=M/2;for(int j=0;j<10;j++){U m=M/ps[j];int inv=1;while(m*inv%ps[j]!=1)inv++;x=(x+U(r[j])*m*inv)%M;}return x;}
void scan(Bits S,int j,U mass){nodes++;int n=S.count();if(j==10){leaves++;if(n<=T)assert(solutions.emplace(crt(),n).second);return;}int upper=0;for(int k=j;k<10;k++){int mx=0;for(const auto&A:allowed[k])mx=max(mx,int((S&~A).count()));upper+=mx;}if(n-upper>T){pruned+=mass;return;}for(int a=0;a<ps[j];a++){r[j]=a;scan(S&allowed[j][a],j+1,mass/ps[j]);}}
int main(){vector<U> f{0,1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);vector<U> c;for(U t=1;;t++){W b=1;for(U k=1;k<=t;k++){assert(b*(t+k)%k==0);b=b*(t+k)/k;}assert(b%(t+1)==0);U v=b/(t+1);c.push_back(v);if(v>2*center)break;}set<U> H;for(unsigned s=2;s<f.size();s++)for(U b:c){U h=f[s]+b;if(h<=center-3&&h%2==0)H.insert(h);}assert(H.size()==K);for(int j=0;j<10;j++){allowed[j].resize(ps[j]);for(auto&A:allowed[j])A.set();int i=0;for(U h:H)allowed[j][h%ps[j]].reset(i++);}U total=1;for(int p:ps)total*=p;Bits S;S.set();scan(S,0,total);assert(pruned+leaves==total);cout<<"classes "<<solutions.size()<<" total "<<total<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<"\n";for(auto[n,k]:solutions)cout<<"class "<<n<<" "<<k<<"\n";}
