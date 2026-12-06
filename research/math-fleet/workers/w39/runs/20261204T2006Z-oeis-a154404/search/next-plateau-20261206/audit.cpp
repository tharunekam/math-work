// Independent witness verifier: direct binomial and Fibonacci fast doubling,
// Montgomery modular arithmetic and the first twelve prime bases.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <thread>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using U=uint64_t;using W=__uint128_t;using boost::multiprecision::cpp_int;
std::pair<U,U> fib(unsigned n){if(!n)return {0,1};auto [a,b]=fib(n/2);U c=a*(2*b-a),d=a*a+b*b;return n%2?std::pair<U,U>{d,c+d}:std::pair<U,U>{c,d};}
cpp_int cat(unsigned t){cpp_int a=1;for(unsigned j=1;j<=t;j++){a*=t+j;a/=j;}return a/(t+1);}
struct Mod{U n,inv,one,r2;explicit Mod(U x):n(x){U a=1;for(int j=0;j<6;j++)a*=2-x*a;inv=-a;one=(W(1)<<64)%x;r2=W(one)*one%x;}U mul(U a,U b)const{W t=W(a)*b;U k=U(t)*inv;W u=t+W(k)*n;U z=u>>64;return z>=n?z-n:z;}U exp(U a,U e)const{U x=one,y=mul(a%n,r2);for(;e;e>>=1){if(e&1)x=mul(x,y);y=mul(y,y);}return x;}};
bool prime(U n){if(n<3||n%2==0)return false;assert(n<5000000000000001ULL);Mod m(n);U e=n-1;unsigned s=0;while(!(e&1)){e/=2;++s;}for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){if(a%n==0)continue;U z=m.exp(a,e),neg=n-m.one;if(z==m.one||z==neg)continue;bool ok=false;for(unsigned j=1;j<s;j++){z=m.mul(z,z);if(z==neg){ok=true;break;}}if(!ok)return false;}return true;}
void verify(unsigned phase,const std::vector<U>&h,U L,U H,U M){std::string tag="phase"+std::to_string(phase);std::ifstream sum(tag+".summary"),raw(tag+".u16",std::ios::binary),low(tag+".low.tsv");unsigned id;U r,first,last,N,skipped,unit,tests,h0,h1,h2,h3,h4;assert(sum>>id>>r>>first>>last>>N>>skipped>>unit>>tests>>h0>>h1>>h2>>h3>>h4);assert(id==phase&&first>=L&&first-L<M&&first%M==r&&last==first+(N-1)*M&&last<=H&&H-last<M&&skipped==0&&h0+h1+h2+h3==0&&h4==N);assert(low.peek()==EOF);std::vector<char> b((std::istreambuf_iterator<char>(raw)),{});assert(b.size()==N*8);for(U k=0,n=first;k<N;k++,n+=M){unsigned prev=0;for(unsigned j=0;j<4;j++){unsigned off=8*k+2*j,x=static_cast<unsigned char>(b[off])+256*static_cast<unsigned char>(b[off+1]);assert(x<h.size()&&(!j||x>prev));prev=x;assert(n>=h[x]+3&&prime(n-h[x]));}}std::ofstream result(tag+".audit");result<<"phase "<<phase<<" targets "<<N<<" certified_witnesses "<<4*N<<" OK\n";}
int main(int argc,char**argv){assert(argc==3);unsigned start=std::stoul(argv[1]),stop=std::stoul(argv[2]);std::ifstream f("inputs.txt");U L,H,M,expected,excluded;assert(f>>L>>H>>M>>expected>>excluded);assert(excluded==0);std::set<U> hh;for(unsigned s=2;fib(s).first+4<=H;s++){U a=fib(s).first;for(unsigned t=1;;t++){cpp_int b=cat(t);if(b+a+3>H)break;U x=a+b.convert_to<U>();assert(x+3<=L);hh.insert(x);}}std::vector<U> h(hh.begin(),hh.end());assert(h.size()==expected);std::vector<std::thread> jobs;for(unsigned p=start;p<stop;p++)jobs.emplace_back(verify,p,std::cref(h),L,H,M);for(auto&t:jobs)t.join();for(unsigned p=start;p<stop;p++){std::ifstream in("phase"+std::to_string(p)+".audit");std::cout<<in.rdbuf();}}
