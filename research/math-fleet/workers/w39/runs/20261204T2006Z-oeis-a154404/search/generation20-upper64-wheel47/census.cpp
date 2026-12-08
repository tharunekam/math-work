#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <omp.h>
using U=uint64_t;using W=__uint128_t;using S=uint16_t;
U mul(U a,U b,U n){return W(a)*b%n;}
U power(U a,U e,U n){U r=1;for(;e;e>>=1,a=mul(a,a,n))if(e&1)r=mul(r,a,n);return r;}
bool prime(U n){
 if(n<2)return false;
 for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(n%p==0)return n==p;
 U d=n-1;int s=0;while(!(d&1)){d>>=1;++s;}
 for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
  a%=n;if(!a)continue;U x=power(a,d,n);if(x==1||x==n-1)continue;
  bool ok=false;for(int j=1;j<s;++j){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;
 }return true;
}
struct Row{U r,first,count;std::vector<S> ids;};
int main(){
 std::ifstream in("input.txt");U lo,hi,M,H,R;in>>lo>>hi>>M>>H>>R;assert(H<65535);std::vector<U> shift(H),mult(H);std::map<U,S> ids;
 for(U k=0;k<H;++k){in>>shift[k]>>mult[k];assert(ids.emplace(shift[k],k).second);}
 std::vector<Row> rows(R);for(auto &r:rows){U k;in>>r.r>>r.first>>r.count>>k;for(U j=0,x;j<k;++j){in>>x;r.ids.push_back(ids.at(x));}}assert(in);
 std::vector<std::vector<std::vector<S>>> data(R);
 #pragma omp parallel for schedule(dynamic,1)
 for(U i=0;i<R;++i){const auto&r=rows[i];auto &v=data[i];v.resize(r.count);for(U j=0;j<r.count;++j){U n=r.first+j*M;assert(n>=lo&&n<=hi&&n%M==r.r);U k=0;for(S id:r.ids)if(prime(n-shift[id])){v[j].push_back(id);k+=mult[id];}assert(k<65535);v[j].insert(v[j].begin(),{S(v[j].size()),S(k)});}}
 std::ofstream out("counts.bin",std::ios::binary);U total=0,primes=0,triples=0,minD=65535,minI=65535;std::map<U,U> histD,histI;
 for(U i=0;i<R;++i)for(auto&v:data[i]){for(S w:v){out.put(w&255);out.put(w>>8);}++total;primes+=v[0];triples+=v[1];++histD[v[0]];++histI[v[1]];minD=std::min(minD,U(v[0]));minI=std::min(minI,U(v[1]));}
 assert(out);out.close();std::cout<<"COMPLETE "<<total<<" "<<primes<<" "<<triples<<" "<<minD<<" "<<minI<<"\n";
 for(U i=0;i<R;++i)for(U j=0;j<rows[i].count;++j){const auto&v=data[i][j];if(v[0]==minD||v[1]==minI)std::cout<<"MIN "<<rows[i].first+j*M<<" "<<v[0]<<" "<<v[1]<<"\n";}
 for(auto [k,n]:histD)std::cout<<"DISTINCT "<<k<<" "<<n<<"\n";for(auto [k,n]:histI)std::cout<<"INDEXED "<<k<<" "<<n<<"\n";
}
