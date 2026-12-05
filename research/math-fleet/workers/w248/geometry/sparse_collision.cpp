#include <algorithm>
#include <array>

#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64=std::uint64_t;
using i64=std::int64_t;
struct Mat { i64 a,b,c,d; };
static Mat S(Mat x){return {x.b,-x.a,x.d,-x.c};}
static Mat T(Mat x,int e){return {x.a,x.b+e*x.a,x.c,x.d+e*x.c};}
static u64 frob(Mat x){return static_cast<u64>(x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d);}
struct Survey {
  int n,M;
  u64 terminal;
  std::vector<u64> thresholds,seen,kept;
  std::array<std::ofstream,128> os;
  std::filesystem::path dir;
  Survey(int nn,int mm,std::filesystem::path p,const char* thresholds_file):n(nn),M(mm),seen(mm+1),kept(mm+1),dir(p){
    if(n<=2*M||M>=64||static_cast<__uint128_t>(n)*n*n*n*64 >= (static_cast<__uint128_t>(1)<<64))throw std::runtime_error("input bounds");
    std::ifstream f(thresholds_file);int announced_n,announced_M;f>>announced_n>>announced_M>>terminal;
    if(announced_n!=n||announced_M!=M||terminal<=u64(M)*M+2)throw std::runtime_error("invalid verified thresholds");
    for(int i=0;i<=M;i++){u64 t=0;if(!(f>>t))throw std::runtime_error("threshold count");thresholds.push_back(t);}
    std::filesystem::create_directories(dir);
    for(unsigned k=0;k<os.size();k++)os[k].open(dir/std::to_string(k),std::ios::binary|std::ios::trunc);
  }
  u64 id(Mat x){u64 h=0;for(auto v:{x.a,x.b,x.c,x.d}){i64 a=v%n;if(a<0)a+=n;h=h*n+static_cast<u64>(a);}return h;}
  void emit(Mat x,int d){if(d>M)return;if(frob(x)<terminal)return;kept[d]++;u64 q=std::min(id(x),id({-x.a,-x.b,-x.c,-x.d}));
    u64 h=q;h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;h=(h^(h>>27))*0x94d049bb133111ebULL;unsigned b=(h^(h>>31))%os.size();
    const u64 entry=q*64+static_cast<u64>(d);os[b].write(reinterpret_cast<const char*>(&entry),sizeof(entry));}
  void tree(Mat g,int depth,int e){if(depth>=M||frob(g)<thresholds[depth])return;seen[depth]++;
    const auto a=T(g,-e),b=T(S(g),e);emit(a,depth+1);emit(S(a),depth+2);emit(b,depth+2);emit(S(b),depth+3);
    tree(a,depth+1,e);tree(b,depth+2,-e);}
  void run(){Mat one{1,0,0,1};emit(one,0);emit(S(one),1);tree(one,0,1);tree(one,0,-1);
    std::vector<u64> delta(M+1);u64 bytes=0;for(unsigned k=0;k<os.size();k++){os[k].close();if(!os[k])throw std::runtime_error("write failed");auto path=dir/std::to_string(k);
      const auto N=std::filesystem::file_size(path);if(N%sizeof(u64))throw std::runtime_error("record size");bytes+=N;
      std::vector<u64>v(N/sizeof(u64));std::ifstream in(path,std::ios::binary);in.read(reinterpret_cast<char*>(v.data()),N);if(!in)throw std::runtime_error("read failed");
      std::sort(v.begin(),v.end());for(std::size_t j=1;j<v.size();j++)if(v[j]/64==v[j-1]/64)delta[v[j]%64]++;
      std::filesystem::remove(path);}std::filesystem::remove(dir);
    std::cout<<"{\"n\":"<<n<<",\"max_radius\":"<<M<<",\"bytes\":"<<bytes<<",\"sphere_losses\":[";
    for(int i=0;i<=M;i++){if(i)std::cout<<',';std::cout<<"["<<i<<','<<delta[i]<<','<<2*delta[i]<<"]";}std::cout<<"],\"faces_visited\":[";
    for(int i=0;i<=M;i++){if(i)std::cout<<',';std::cout<<seen[i];}std::cout<<"],\"large_norm_endpoints\":[";
    for(int i=0;i<=M;i++){if(i)std::cout<<',';std::cout<<kept[i];}std::cout<<"]}\n";
  }
};
int main(int argc,char** argv){if(argc!=5)return 1;Survey(std::stoi(argv[1]),std::stoi(argv[2]),argv[3],argv[4]).run();}
