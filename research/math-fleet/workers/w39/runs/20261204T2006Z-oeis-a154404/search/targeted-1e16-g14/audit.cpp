#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
#include <omp.h>
using U=uint64_t;using W=__uint128_t;using boost::multiprecision::cpp_int;
U multiply(U x,U y,U p){return W(x)*y%p;}
// First twelve prime bases: Sorenson and Webster, Math. Comp. 86 (2017),
// least simultaneous strong pseudoprime 318665857834031151167461.
bool isprime(U p){
 if(p<2)return false;
 const U bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(U a:bases)if(p%a==0)return p==a;
 U d=p-1;int s=0;while(d%2==0){++s;d/=2;}
 for(U a:bases){U x=1;for(int k=63-__builtin_clzll(d);k>=0;--k){x=multiply(x,x,p);if((d>>k)&1)x=multiply(x,a,p);}
  if(x==1||x==p-1)continue;int j=1;while(j<s){x=multiply(x,x,p);if(x==p-1)break;++j;}if(j==s)return false;
 }return true;
}
std::pair<U,U> fib(unsigned n){if(!n)return {0,1};auto [a,b]=fib(n/2);U c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<U,U>{d,c+d}:std::pair<U,U>{c,d};}
struct Row{U r,first,count;std::vector<U> h;};
int main(int argc,char**argv){
 assert(argc==3);int begin=std::stoi(argv[1]),end=std::stoi(argv[2]);std::ifstream in("input.txt");U lo,hi,M,H,R;in>>lo>>hi>>M>>H>>R;
 std::map<U,U> inv,independent;for(U i=0,h,m;i<H;++i){in>>h>>m;assert(inv.emplace(h,m).second);}
 std::vector<U> f,c;for(unsigned s=2;fib(s).first<=hi;++s)f.push_back(fib(s).first);
 for(unsigned t=1;;++t){cpp_int b=1;for(unsigned k=1;k<=t;++k)b=b*(t+k)/k;b/=t+1;if(b>hi)break;c.push_back(b.convert_to<U>());}
 for(U x:f)for(U y:c)if(x+y+3<=hi){assert(x+y+3<=lo);++independent[x+y];}
 assert(inv==independent&&lo-inv.rbegin()->first>31&&M==200560490130ULL);
 std::set<U> seen;std::vector<Row> rows(R);for(auto &row:rows){U k;in>>row.r>>row.first>>row.count>>k;row.h.resize(k);for(U &h:row.h)in>>h;assert(seen.insert(row.r).second);assert(row.r<M&&row.first>=lo&&row.first-lo<M&&row.first%M==row.r&&row.first<=hi&&row.count==(hi-row.first)/M+1);std::vector<U> expected;for(auto [h,m]:inv)if(std::gcd((row.r+M-h%M)%M,M)==1)expected.push_back(h);assert(expected==row.h);}
 assert(in&&begin>=0&&end<=int(R)&&begin<end);std::ifstream w("witness-"+std::to_string(begin)+"-"+std::to_string(end)+".bin",std::ios::binary);
 std::vector<std::vector<uint16_t>> words(R);for(int i=begin;i<end;++i){auto &v=words[i];v.resize(rows[i].count*3);for(auto &z:v){int a=w.get(),b=w.get();assert(a>=0&&b>=0);z=a+256*b;}}assert(w.get()==EOF);
 U count=0;
 #pragma omp parallel for reduction(+:count) schedule(dynamic,1)
 for(int i=begin;i<end;++i){auto &r=rows[i];auto &v=words[i];for(U j=0;j<r.count;++j){U n=r.first+j*M;auto a=v[j*3],b=v[j*3+1],c=v[j*3+2];assert(a<b&&b<c&&c<r.h.size());for(auto k:{a,b,c}){U p=n-r.h[k];assert(p>=3&&(p%2)&&p<hi&&isprime(p));}++count;}}
 std::cout<<"AUDITED "<<begin<<" "<<end<<" "<<count<<" "<<3*count<<"\n";
}
