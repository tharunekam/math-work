#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <omp.h>
using U=uint64_t; using W=__uint128_t;
U mul(U a,U b,U n){return W(a)*b%n;}
U powmod(U a,U e,U n){U r=1; for(;e;e>>=1,a=mul(a,a,n))if(e&1)r=mul(r,a,n); return r;}
bool prime(U n){
 if(n<2)return false;
 for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(n%p==0)return n==p;
 U d=n-1; int k=0; while(!(d&1)){d>>=1;++k;}
 for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
  a%=n;if(!a)continue; U x=powmod(a,d,n);if(x==1||x==n-1)continue;
  bool pass=false;for(int j=1;j<k;++j){x=mul(x,x,n);if(x==n-1){pass=true;break;}}if(!pass)return false;
 }return true;
}
struct Row{U r,start,count;std::vector<U> shifts;};
struct Low{U n;std::vector<U> shifts;};
int main(int argc,char**argv){
 assert(argc==3);int begin=std::stoi(argv[1]),end=std::stoi(argv[2]);std::ifstream in("input.txt");
 U lo,hi,mod,H,R;in>>lo>>hi>>mod>>H>>R;std::map<U,U> inv;for(U i=0,h,c;i<H;++i){in>>h>>c;inv[h]=c;}
 std::vector<Row> rows(R);for(auto &row:rows){U k;in>>row.r>>row.start>>row.count>>k;row.shifts.resize(k);for(auto &h:row.shifts)in>>h;}assert(in&&begin>=0&&end<=int(R)&&begin<end);
 std::vector<std::vector<Low>> lows(R);std::vector<U> totals(R);std::vector<std::vector<uint16_t>> witness(R);
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=begin;i<end;++i){auto &row=rows[i];auto &out=witness[i];out.reserve(3*row.count);
  for(U j=0;j<row.count;++j){U n=row.start+j*mod;assert(n>=lo&&n<=hi&&n%mod==row.r);std::vector<U> hits;
   for(unsigned k=0;k<row.shifts.size();++k){U h=row.shifts[k];if(prime(n-h)){hits.push_back(h);out.push_back(k);if(hits.size()==3)break;}}
   if(hits.size()<3){lows[i].push_back({n,hits});while(hits.size()<3){out.push_back(65535);hits.push_back(0);}}
   ++totals[i];
  }
 }
 std::ofstream out("witness-"+std::to_string(begin)+"-"+std::to_string(end)+".bin",std::ios::binary);
 U total=0,low=0;for(int i=begin;i<end;++i){auto &v=witness[i];assert(v.size()==3*totals[i]);for(uint16_t k:v){out.put(k&255);out.put(k>>8);}total+=totals[i];for(auto &l:lows[i]){++low;std::cout<<"LOW "<<l.n<<" "<<l.shifts.size();for(U h:l.shifts)std::cout<<" "<<h;std::cout<<"\n";}}
 std::cout<<"COMPLETE "<<begin<<" "<<end<<" "<<total<<" "<<low<<"\n";
}
