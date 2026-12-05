#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using U=uint64_t;
using Six=std::array<int,6>;
int main(int argc,char**argv){
 if(argc!=3){std::cerr<<"usage: gaps N workdir\n";return 2;}
 int n=std::stoi(argv[1]);if(n<1||n>60000)return 2;
 std::filesystem::path dir(argv[2]);std::filesystem::create_directories(dir);
 std::vector<U> cube(n+1);for(U i=1;i<=U(n);++i)cube[i]=i*i*i;
 std::array<std::ofstream,16> out;
 std::array<std::vector<U>,16> buffers;
 std::array<U,16> counts{};
 for(int k=0;k<16;++k){out[k].open(dir/("bucket"+std::to_string(k)),std::ios::binary);if(!out[k])return 3;buffers[k].reserve(65536);}
 auto flush=[&](int k){auto& v=buffers[k];out[k].write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(U));if(!out[k])throw std::runtime_error("write");v.clear();};
 U pairs=0;
 for(int a=1;a<=n;++a)for(int b=a+3;b<=n;b+=3){
  U d=cube[b]-cube[a];assert(d%9==0);int k=(d/9)%16;buffers[k].push_back((d<<16)|U(a));++counts[k];++pairs;if(buffers[k].size()==65536)flush(k);
 }
 for(int k=0;k<16;++k){flush(k);out[k].close();}
 U expected=0;for(int r=1;r<=3;++r){U m=n<r?0:(n-r)/3+1;expected+=m*(m-1)/2;}assert(pairs==expected);
 U groups=0,triple_groups=0,max_mult=0,triples=0,distinct=0;
 std::set<Six> strips;
 for(int k=0;k<16;++k){
  auto p=dir/("bucket"+std::to_string(k));assert(std::filesystem::file_size(p)==counts[k]*sizeof(U));
  std::vector<U> v(counts[k]);std::ifstream in(p,std::ios::binary);in.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(U));if(!in&&v.size())return 4;in.close();std::filesystem::remove(p);
  std::sort(v.begin(),v.end());
  for(size_t i=0,j;i<v.size();i=j){U d=v[i]>>16;for(j=i+1;j<v.size()&&v[j]>>16==d;++j){};++groups;max_mult=std::max(max_mult,U(j-i));if(j-i<3)continue;++triple_groups;
   std::vector<std::pair<int,int>> reps;
   for(size_t h=i;h<j;++h){int a=v[h]&65535;U z=cube[a]+d;auto b=std::lower_bound(cube.begin()+a+1,cube.end(),z);assert(b!=cube.end()&&*b==z);reps.emplace_back(a,int(b-cube.begin()));}
   for(size_t a=0;a<reps.size();++a)for(size_t b=a+1;b<reps.size();++b)for(size_t c=b+1;c<reps.size();++c){++triples;Six s{reps[a].first,reps[a].second,reps[b].first,reps[b].second,reps[c].first,reps[c].second};std::set<int> u(s.begin(),s.end());if(u.size()!=6)continue;++distinct;int g=0;for(int x:s)g=std::gcd(g,x);for(int& x:s)x/=g;strips.insert(s);}
  }
  std::cerr<<"bucket "<<k<<" done, strips="<<strips.size()<<"\n";
 }
 std::ofstream f(dir/"strips.tsv");for(auto s:strips){for(int i=0;i<6;++i)f<<s[i]<<(i==5?'\n':'\t');}if(!f)return 5;
 std::cout<<"{\"root_bound\":"<<n<<",\"pairs\":"<<pairs<<",\"gap_groups\":"<<groups<<",\"triple_groups\":"<<triple_groups<<",\"max_multiplicity\":"<<max_mult<<",\"triples\":"<<triples<<",\"six_distinct\":"<<distinct<<",\"primitive_strips\":"<<strips.size()<<",\"complete\":true}\n";
}
