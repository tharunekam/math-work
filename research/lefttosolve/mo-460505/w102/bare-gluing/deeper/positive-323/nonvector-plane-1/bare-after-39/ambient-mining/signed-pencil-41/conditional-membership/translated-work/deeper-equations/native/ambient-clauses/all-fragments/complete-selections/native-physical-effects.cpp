// Derive positive and negative incidence-class consequences of each native signed family.
// The stream stores (canonicalFamily, class, polarity) tuples as three little-endian uint32s.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187, F=3481;
int table81[81][81], negative[N];
int add(int a,int b){return table81[a%81][b%81]+81*table81[a/81][b/81];}
int representative(int d){return min(d,negative[d]);}
set<int> axes(int d,int t){return {d,representative(add(d,t)),representative(add(negative[d],t))};}
template<class T> vector<T> read(const string& path,size_t size){
 vector<T> data(size);ifstream f(path,ios::binary);
 if(!f.read(reinterpret_cast<char*>(data.data()),size*sizeof(T))||f.peek()!=EOF)throw runtime_error(path);
 return data;
}
int main(int argc,char**argv){
 if(argc!=4)throw runtime_error("usage: native-physical-effects first-fragment past-last output");
 int first=stoi(argv[1]),past=stoi(argv[2]);if(first<0||past>F||first>=past)throw runtime_error("fragment range");
 for(int x=0;x<81;x++)for(int y=0;y<81;y++)for(int i=1;i<81;i*=3)table81[x][y]+=((x/i+y/i)%3)*i;
 for(int x=0;x<N;x++)negative[x]=add(x,x);
 auto bank=read<uint8_t>("native.bin",3299120);set<int> families;
 for(size_t i=0;i<bank.size();i+=55)for(size_t j=i+3;j<i+55;j+=4){
  int d=bank[j]+256*bank[j+1],t=bank[j+2]+256*bank[j+3];families.insert(*axes(d,t).begin()*N+t);
 }
 auto flags=read<uint8_t>("physical-6118.bin",N*F);auto ids=read<uint32_t>("export.groups",N*F);
 vector<uint8_t> truth(N*F);for(int j=0;j<N*F;j++)truth[ids[j]]|=flags[j];
 vector<pair<int,int>> anchors;
 for(int f=first;f<past;f++)for(int x=0;x<N;x++)if(flags[f*N+x]==1)anchors.emplace_back(f,x);
 ofstream out(argv[3],ios::binary);size_t n=0;
 for(int fam:families){
  int t=fam%N;map<uint32_t,uint32_t> consequences;
  for(int d:axes(fam/N,t))for(int u:{d,negative[d]})for(auto [f,x]:anchors){
   int y=add(x,u),z=add(t,negative[add(x,y)]);if(y>=z)continue;
   uint32_t a=ids[f*N+y],b=ids[f*N+z];int v=truth[a],w=truth[b];
   if(v==3||w==3)throw runtime_error("inconsistent starting polarities");
   if(v&&w&&v!=w){consequences[N*F]|=3;continue;}
   if(v&&!w)consequences[b]|=v;
   if(w&&!v)consequences[a]|=w;
  }
  for(auto [a,v]:consequences){
   uint32_t packet[3]={static_cast<uint32_t>(fam),a,v};out.write(reinterpret_cast<char*>(packet),12);n++;
  }
 }
 if(!out)throw runtime_error("output write");
 cout<<families.size()<<" native signed families, "<<anchors.size()<<" old anchors, "<<n<<" distinct family-class polarities"<<endl;
}
