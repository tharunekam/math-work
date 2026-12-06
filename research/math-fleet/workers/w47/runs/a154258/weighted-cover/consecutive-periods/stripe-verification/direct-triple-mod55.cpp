#include <array>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <bit>
#include <fstream>
#include <limits>
#include <utility>
#include <map>
#include <sstream>
#include <string>
using namespace std;
using u64=uint64_t;using u32=uint32_t;
struct Bin{int h,g,bi,bj,a,b; vector<u32> A,C;};
int crt(int x,int a,int y,int b){for(int j=x;j<a*b;j+=a)if(j%b==y)return j;throw 1;}
vector<int> fib(int p){vector<int> f{0,1};for(int i=2;i<500;i++)f.push_back((f[i-1]+f[i-2])%p);return f;}
int shift(const vector<int>& f,int h,int g,int i,int j,int p){const int y=f[2*g+12*j];return (f[2*h+12*i]+1LL*y*y)%p;}
int main(int argc,char**argv){
 if(argc!=6)return 2;const int p5=stoi(argv[1]),p3=stoi(argv[2]),pm=stoi(argv[3]);int lower[2][483],lens[36][2];for(auto& z:lower)for(auto& x:z)cin>>x;for(auto& z:lens)for(auto& x:z)cin>>x;if(!cin)return 3;
 auto f5=fib(p5),f3=fib(p3),fm=fib(pm);array<int,3> lp{3,7,23};array<vector<int>,3> lf{fib(3),fib(7),fib(23)};
 for(int parity=0;parity<2;parity++){
 vector<Bin> bins;u64 ok[483][4]={};vector<vector<array<u32,512>>> common(36,vector<array<u32,512>>(pm));
 for(int h=0;h<6;h++)for(int g=0;g<6;g++){if(h%3==0&&g%3==0)continue;if((h%3!=0&&g%3!=0)!=parity)continue;
 const int ci=6*h+g;vector<array<u32,9>> masks(pm);
 for(int i=0;i<15;i++)for(int j=0;j<15;j++){const int r=shift(fm,h,g,i,j,pm);masks[r][i%3*3+j%3]|=1u<<(i%5*5+j%5);}
 for(int r=0;r<pm;r++){auto& inter=common[ci][r];inter[0]=(1u<<25)-1;for(int a=1;a<512;a++)inter[a]=inter[a&(a-1)]&masks[r][countr_zero((unsigned)a)];}
 for(int bi=0;bi<2;bi++)for(int bj=0;bj<2;bj++){
 const int idx=bins.size();Bin z{h,g,bi,bj,lens[ci][0],lens[ci][1],vector<u32>(p3),vector<u32>(p5)};
 for(int i=bi;i<6;i+=2)for(int j=bj;j<6;j+=2){const int r=shift(f3,h,g,i,j,p3);z.A[r]|=1u<<(i%3*3+j%3);}
 for(int i=bi;i<10;i+=2)for(int j=bj;j<10;j+=2){const int r=shift(f5,h,g,i,j,p5);z.C[r]|=1u<<(i%5*5+j%5);}
 for(int k=0;k<4;k++){const int i=bi+2*(k/2),j=bj+2*(k%2);
  const int r3=shift(lf[0],h,g,i,j,lp[0]),r7=shift(lf[1],h,g,i,j,lp[1]),r23=shift(lf[2],h,g,i,j,lp[2]);
  for(int s=0;s<483;s++)if(s%3!=r3&&s/3%7!=r7&&s/21!=r23)ok[s][k]|=u64(1)<<idx;}
 bins.push_back(std::move(z));}}
 if(bins.size()!=64)throw 2;
 vector<unsigned> subsets[10];for(unsigned m=1;m<512;m++)subsets[popcount(m)].push_back(m);
 struct BinaryLow{int label;array<int,8> vals;};
 vector<BinaryLow> low;const array<int,8> bp{3,7,23,47,769,1103,2207,3167};array<vector<int>,8> bf;for(int j=0;j<8;j++)bf[j]=fib(bp[j]);
 for(const auto& z:bins){const int label=&z-bins.data();for(int i=z.bi;i<16;i+=2)for(int j=z.bj;j<16;j+=2){BinaryLow x;x.label=label;for(int a=0;a<8;a++)x.vals[a]=shift(bf[a],z.h,z.g,i,j,bp[a]);low.push_back(x);}}
 const array<long long,2> base{148570814888488195LL,148801162574507267LL};map<pair<u64,int>,int> fineCache;
 auto fineLower=[&](u64 bad,int sig){const auto key=make_pair(bad,sig);auto old=fineCache.find(key);if(old!=fineCache.end())return old->second;
 array<vector<int>,5> freq;array<int,5> peak{};for(int j=0;j<5;j++)freq[j].assign(bp[j+3],0);
 int count=0;for(auto& row:low){if((bad>>row.label)&1)continue;const auto& v=row.vals;if(v[0]==sig%3||v[1]==sig/3%7||v[2]==sig/21)continue;
 ++count;for(int j=0;j<5;j++)peak[j]=max(peak[j],++freq[j][v[j+3]]);}
 for(auto z:peak)count-=z;fineCache[key]=count;return count;};
 long long oldSigs=0;int minFine=65536;
 int full55[36][55];{ifstream box(argv[5]);for(int c=0;c<36;c++)for(int w=0;w<55;w++)box>>full55[c][w];if(!box)throw 3;}
 const auto f5regular=fib(5),f11regular=fib(11);u32 allow[36][55]={};
 for(int h=0;h<6;h++)for(int g=0;g<6;g++)for(int i=0;i<5;i++)for(int j=0;j<5;j++){
 const int c=6*h+g,v5=shift(f5regular,h,g,i,j,5),v11=shift(f11regular,h,g,i,j,11);
 for(int w=0;w<55;w++)if(v5!=w%5&&v11!=w%11)allow[c][w]|=1u<<(5*i+j);}
 long long inputs=0,coreSurvivors=0,survivors=0;map<pair<u64,int>,int> marginCache;int minimum=5000;
 ifstream candidates(argv[4]);string line;while(getline(candidates,line)){
 if(!line.starts_with("pending "))continue;
 istringstream in(line);string tag;int k,r5,r3,rm,sig,oldPossible,oldBound,oldFine;u64 first;
 in>>tag>>k>>r5>>r3>>rm>>sig>>oldPossible>>oldBound>>oldFine>>first;if(!in)throw 4;if(k!=parity)continue;inputs++;
 for(int w=0;w<55;w++){u64 active=0;for(int bit=0;bit<64;bit++){
 if(((first>>bit)&1)==0)continue;
 const auto& z=bins[bit];const int c=6*z.h+z.g,b=full55[c][w];const u32 A=z.A[r3],C=z.C[r5],V=allow[c][w];
 const int needed=z.a-popcount(A);bool bad=needed<=0||popcount(C&V)>=b;if(!bad){
  const auto& m=common[c][rm];for(unsigned u:subsets[needed])if((u&A)==0&&popcount((m[u]|C)&V)>=b){bad=true;break;}}
 if(bad)active|=u64(1)<<bit;}
 int possible=0;for(int u=0;u<4;u++)possible+=popcount(active&ok[sig][u]);if(possible<lower[parity][sig])continue;++coreSurvivors;
 const int n=fineLower(active,sig);minimum=min(minimum,n);if((__int128)(n-1112)*((__int128)1<<60)+(__int128)4096*base[k]>0)continue;
 ++survivors;cout<<"pending55 "<<k<<" "<<r5<<" "<<r3<<" "<<rm<<" "<<sig<<" "<<w<<" "<<possible<<" "<<n<<" "<<active<<"\n";
 }}
 cout<<"summary55 "<<p5<<" "<<p3<<" "<<pm<<" "<<parity<<" "<<inputs<<" "<<55*inputs<<" "<<coreSurvivors<<" "<<survivors<<" "<<minimum<<"\n";

 }
}
