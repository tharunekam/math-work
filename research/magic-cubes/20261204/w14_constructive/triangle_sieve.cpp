#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
uint32_t u32(ifstream& f){uint32_t n;f.read(reinterpret_cast<char*>(&n),sizeof(n));return n;}
template<class T> vector<T> get(ifstream& f,size_t n){vector<T> a(n);f.read(reinterpret_cast<char*>(a.data()),n*sizeof(T));return a;}
struct Prime {vector<uint16_t> left;vector<uint64_t> masks;};
void write_index(int a,int h){int n=2*h+1,m=n*n*n;for(int i=0;i<4;i++,m/=n){cout<<' '<<a/m-h;a%=m;}}
int main(int argc,char** argv){
 if(argc!=2)return 1;
 ifstream f(argv[1],ios::binary);const int H=u32(f),s=u32(f),np=u32(f),nw=(s+63)/64,origin=s/2;
 vector<Prime> primes;
 for(int i=0;i<np;i++){
  int p=u32(f),nl=u32(f),nr=u32(f);Prime a;
  a.left=get<uint16_t>(f,s);auto right=get<uint16_t>(f,s);auto ok=get<uint8_t>(f,nl*nr);
  a.masks.resize(nl*nw);
  for(int l=0;l<nl;l++)for(int j=0;j<s;j++)if(j!=origin&&ok[l*nr+right[j]])a.masks[l*nw+j/64]|=uint64_t(1)<<(j%64);
  primes.emplace_back(move(a));
 }
 if(!f||np==0)throw runtime_error("invalid tables");
 uint64_t total=0;vector<const uint64_t*> rows(np);
 for(int i=0;i<s;i++)if(i!=origin){
  for(int p=0;p<np;p++)rows[p]=&primes[p].masks[primes[p].left[i]*nw];
  for(int w=0;w<nw;w++){
   uint64_t mask=rows[0][w];
   for(int p=1;mask&&p<np;p++)mask&=rows[p][w];
   while(mask){int bit=countr_zero(mask);mask&=mask-1;total++;write_index(i,H);write_index(w*64+bit,H);cout<<'\n';}
  }
 }
 cerr<<"source box "<<H<<" nontrivial pairs "<<uint64_t(s-1)*(s-1)<<" good primes "<<np<<" survivors "<<total<<"\n";
}
