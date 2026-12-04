#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Table{uint32_t p,n;vector<uint16_t> l,r;vector<uint8_t> allowed;};
uint32_t u32(ifstream& f){uint32_t x;f.read(reinterpret_cast<char*>(&x),sizeof(x));return x;}
template<class T> void load(ifstream& f,vector<T>& v,size_t n){v.resize(n);f.read(reinterpret_cast<char*>(v.data()),n*sizeof(T));}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 ifstream f(argv[1],ios::binary);int H=u32(f),s=u32(f),m=s*s,n=u32(f);vector<Table> t(n);
 for(auto& a:t){a.p=u32(f);a.n=u32(f);load(f,a.l,m);load(f,a.r,m);load(f,a.allowed,a.n*a.n);}
 if(!f)throw runtime_error("truncated sieve table");
 uint64_t count=0;
 for(int i=0;i<m;i++)for(int j=0;j<m;j++){
   bool ok=true;for(const auto& a:t)if(!a.allowed[a.l[i]*a.n+a.r[j]]){ok=false;break;}
   if(ok){cout<<i/s-H<<" "<<i%s-H<<" "<<j/s-H<<" "<<j%s-H<<"\n";count++;}
 }
 cerr<<"box "<<H<<" total "<<uint64_t(m)*m<<" survivors "<<count<<" good primes "<<n<<"\n";
}
