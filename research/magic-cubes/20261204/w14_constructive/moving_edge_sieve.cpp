#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Table{uint32_t prime,n,size;vector<uint16_t> qid,left,right,sum;vector<uint8_t> allowed;};
uint32_t u32(ifstream& f){uint32_t x;f.read(reinterpret_cast<char*>(&x),sizeof(x));return x;}
template<class T> void load(ifstream& f,vector<T>& v,size_t n){v.resize(n);f.read(reinterpret_cast<char*>(v.data()),n*sizeof(T));}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 ifstream f(argv[1],ios::binary);int D=u32(f),H=u32(f),nq=u32(f),nt=u32(f),s=2*H+1,m=s*s;vector<Table> tables(nt);
 for(auto& t:tables){
  t.prime=u32(f);t.n=u32(f);t.size=u32(f);
  load(f,t.qid,nq);load(f,t.left,m);load(f,t.right,m);load(f,t.sum,t.n*t.n);load(f,t.allowed,t.n*t.size);
 }
 if(!f)throw runtime_error("truncated table");
 uint64_t count=0;
 for(int q=0;q<nq;q++)for(int l=0;l<m;l++)for(int r=0;r<m;r++){
  bool ok=true;
  for(auto& t:tables){
   int id=t.sum[t.left[l]*t.n+t.right[r]];
   if(!t.allowed[t.qid[q]*t.n+id]){ok=false;break;}
  }
  if(ok){cout<<q<<" "<<l/s-H<<" "<<l%s-H<<" "<<r/s-H<<" "<<r%s-H<<"\n";count++;}
 }
 cerr<<"positive-oriented offsets "<<nq<<" source box "<<H<<" source-offset pairs "<<uint64_t(nq)*m*m<<" survivors "<<count<<" primes "<<nt<<"\n";
}
