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
using U=uint64_t;using W=__uint128_t;using S=uint16_t;using boost::multiprecision::cpp_int;
// Sorenson--Webster, Math. Comp. 86 (2017): first 12 prime bases are deterministic here.
bool isprime(U n){
 if(n<2)return false;const U bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(U a:bases)if(n%a==0)return n==a;
 U d=n-1;int s=0;while(d%2==0){++s;d/=2;}
 for(U a:bases){U x=1;for(int k=63-__builtin_clzll(d);k>=0;--k){x=W(x)*x%n;if((d>>k)&1)x=W(x)*a%n;}
  if(x==1||x==n-1)continue;int j=1;while(j<s){x=W(x)*x%n;if(x==n-1)break;++j;}if(j==s)return false;
 }return true;
}
std::pair<cpp_int,cpp_int> fib(unsigned s){if(!s)return {0,1};auto [a,b]=fib(s/2);cpp_int c=a*(2*b-a),d=a*a+b*b;return s%2?std::pair<cpp_int,cpp_int>{d,c+d}:std::pair<cpp_int,cpp_int>{c,d};}
struct Row{U r,first,count;std::vector<S> ids;};
int main(int argc,char**argv){
 std::ifstream in("input.txt");U lo,hi,M,H,R;in>>lo>>hi>>M>>H>>R;assert(M==614889782588491410ULL&&H<65535);std::map<U,U> inv,other;std::vector<U> h,m;for(U k=0,x,c;k<H;++k){in>>x>>c;assert(inv.emplace(x,c).second);h.push_back(x);m.push_back(c);}assert(std::is_sorted(h.begin(),h.end()));
 std::vector<cpp_int> fs,cs;for(unsigned s=2;;++s){cpp_int a=fib(s).first;if(a>hi)break;fs.push_back(a);}for(unsigned t=1;;++t){cpp_int a=1;for(unsigned k=1;k<=t;++k)a=a*(t+k)/k;a/=t+1;if(a>hi)break;cs.push_back(a);}
 for(auto&a:fs)for(auto&b:cs){cpp_int x=a+b;if(x+3<=hi){assert(x+3<=lo);++other[x.convert_to<U>()];}}
 assert(inv==other&&lo-h.back()>47);std::set<U> seen;std::vector<Row> rows(R);
 for(auto&r:rows){U k;in>>r.r>>r.first>>r.count>>k;assert(r.r<M&&seen.insert(r.r).second&&r.first>=lo&&r.first-lo<M&&r.first<=hi&&r.first%M==r.r&&r.count==(hi-r.first)/M+1);for(U j=0,x;j<k;++j){in>>x;auto it=std::lower_bound(h.begin(),h.end(),x);assert(it!=h.end()&&*it==x);r.ids.push_back(it-h.begin());}std::vector<S> expected;for(U j=0;j<H;++j)if(std::gcd((r.r+M-h[j]%M)%M,M)==1)expected.push_back(j);assert(expected==r.ids);}
 assert(in);std::ifstream data("counts.bin",std::ios::binary);auto word=[&](){int a=data.get(),b=data.get();assert(a>=0&&b>=0);return S(a+256*b);};
 std::vector<std::vector<std::vector<S>>> records(R);for(U i=0;i<R;++i){auto&v=records[i];v.resize(rows[i].count);for(auto&rec:v){S d=word(),k=word();rec={d,k};for(U j=0;j<d;++j)rec.push_back(word());}}assert(data.get()==EOF);
 U count=0,tests=0,distinct=0,indexed=0;
 U begin=argc>1?std::stoull(argv[1]):0,end=argc>2?std::stoull(argv[2]):R;assert(begin<end&&end<=R);
 #pragma omp parallel for schedule(dynamic,1) reduction(+:count,tests,distinct,indexed)
 for(U i=begin;i<end;++i){const auto&r=rows[i];for(U j=0;j<r.count;++j){U n=r.first+j*M,k=0;std::vector<S> exact;for(S id:r.ids){U p=n-h[id];assert(p>47&&p%2);if(isprime(p)){exact.push_back(id);k+=m[id];}++tests;}const auto&rec=records[i][j];assert(rec[0]==exact.size()&&rec[1]==k&&std::equal(exact.begin(),exact.end(),rec.begin()+2,rec.end()));++count;distinct+=exact.size();indexed+=k;}}
 std::cout<<"AUDITED "<<begin<<" "<<end<<" "<<count<<" "<<tests<<" "<<distinct<<" "<<indexed<<"\n";
}
