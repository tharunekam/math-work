#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;using U=uint64_t;using W=__uint128_t;
struct Q{U n,d;int support;};
int main(int argc,char**argv){
 if(argc!=4)return 2;int H=stoi(argv[1]);ifstream input(argv[2]);ofstream out(argv[3]);int r;U a,b;vector<vector<Q>> qs(H+1);
 while(input>>r>>a>>b){if(r>H)continue;for(int h=r;h<=H;h+=r){qs[h].push_back({a,b,r});if(a!=b)qs[h].push_back({b,a,r});}}
 vector<int>sp(H+1);for(int p=2;p<=H;p++)if(!sp[p])for(int j=p;j<=H;j+=p)if(!sp[j])sp[j]=p;
 U pairs=0,rows=0,raw=0;for(int h=2;h<=H;h+=2){
  int t=h;vector<int>ps;bool ns=false;while(t>1){int q=sp[t];t/=q;if(t%q==0){ns=true;break;}ps.push_back(q);}if(ns)continue;
  auto &w=qs[h];sort(w.begin(),w.end(),[](const Q &x,const Q&y){return W(x.n)*y.d<W(y.n)*x.d;});
  for(size_t i=0;i<w.size();i++)for(size_t j=i+1;j<w.size();j++){
   auto L=w[i],z=w[j];if(W(z.n)*L.d>W(2*L.n+L.d)*z.d)break;pairs++;
   W delta=W(z.n)*L.d-W(L.n)*z.d;int m=1;
   for(int q:ps){bool div=false;while(delta%q==0){delta/=q;div=true;}if(div||L.support%q==0||z.support%q==0)m*=q;}
   if(delta!=1)continue;raw++;if(m!=h)continue;rows++;out<<h<<' '<<L.n<<' '<<L.d<<' '<<z.n<<' '<<z.d<<'\n';
  }
 }cerr<<"bound="<<H<<" comparisons="<<pairs<<" valid="<<raw<<" distinct="<<rows<<"\n";
}