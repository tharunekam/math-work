#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;using W=__uint128_t;
const U P=2147483647;
U pw(U x,U e){U y=1;while(e){if(e&1)y=y*x%P;x=x*x%P;e>>=1;}return y;}
struct Q{U n,d,val,inv;};
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream in(argv[1]);ofstream out(argv[2]);
 set<pair<U,U>> vals;U a,b;
 while(in>>a>>b){vals.emplace(a,b);vals.emplace(b,a);}
 vector<Q> qs;unordered_set<U> delta;
 for(auto [n,d]:vals){if(!n||!d||!(n%P)||!(d%P))return 3;U h=(n%P)*pw(d%P,P-2)%P;
 qs.push_back({n,d,h,pw(h,P-2)});delta.insert((1+h)%P);}
 sort(qs.begin(),qs.end(),[](const Q &x,const Q&y){return W(x.n)*y.d<W(y.n)*x.d;});
 U checks=0,hits=0;
 for(size_t i=0;i<qs.size();i++){const Q&x=qs[i];
 for(size_t j=i+1;j<qs.size();j++){
 const Q&z=qs[j];if(W(z.n)*x.d>W(2*x.n+x.d)*z.d)break;
 ++checks;if(!delta.count(z.val*x.inv%P))continue;
 out<<x.n<<" "<<x.d<<" "<<z.n<<" "<<z.d<<"\n";++hits;
 }}
 cerr<<"vertices="<<qs.size()<<" comparisons="<<checks<<" modular_hits="<<hits<<"\n";
}