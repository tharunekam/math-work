#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
constexpr array<int,23> mods={8,9,5,7,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61};
using Masks=array<U,mods.size()>;
struct Row{U h,d;Masks mask;};
int main(int argc,char**argv){if(argc!=3)return 2;ifstream in(argv[1]);ofstream out(argv[2]);U A,B,g,total=0,accepted=0,pruned=0,regions=0;int n;
 while(in>>A>>B>>g>>n){
  ++regions;vector<Row> rows(n);
  for(auto&r:rows){in>>r.h>>r.d;for(int j=0;j<(int)mods.size();j++){int m=mods[j];U squares=0,mask=0;for(int y=0;y<m;y++)squares|=U(1)<<((r.d%m)*y*y%m);for(int x=0;x<m;x++)if(squares&(U(1)<<((1+(r.h/g%m)*x)%m)))mask|=U(1)<<x;r.mask[j]=mask;}}
  Masks start;start.fill(~U(0));array<int,6> idx;
  auto visit=[&](auto&& self,int low,int lev,U hG,const Masks &cur)->void{
   for(int i=low;i<=n-(6-lev);i++){Masks next;bool ok=true;for(int j=0;j<(int)mods.size();j++){next[j]=cur[j]&rows[i].mask[j];if(!next[j]){ok=false;break;}}++total;if(!ok){++pruned;continue;}
    idx[lev]=i;U ng=gcd(hG,rows[i].h);if(lev<5){self(self,i+1,lev+1,ng,next);continue;}if(ng!=g)continue;
    ++accepted;out<<A<<' '<<B<<' '<<g;for(auto i:idx)out<<' '<<rows[i].h<<' '<<rows[i].d;out<<'\n';
   }
  };visit(visit,0,0,0,start);
 }
 cerr<<"regions="<<regions<<" branches="<<total<<" failures="<<pruned<<" frontier="<<accepted<<"\n";
}