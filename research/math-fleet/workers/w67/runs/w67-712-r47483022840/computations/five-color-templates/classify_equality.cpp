#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using Ray=std::array<int64_t,5>;
using Cone=std::array<Ray,5>;
using Coeff=__int128_t;
int index_of_word[5][5][5];
std::map<uint32_t,Ray> zero_models;
struct Read {
  std::ifstream in;
  explicit Read(const char* n):in(n,std::ios::binary){}
  uint8_t get(){int v=in.get();if(v<0)throw std::runtime_error("unexpected EOF");return v;}
  uint32_t u32(){uint32_t v=0;for(int j=0;j<4;j++)v|=uint32_t(get())<<(8*j);return v;}
};
bool zero(uint32_t mask,const Ray& r){
  if(r[4]==0)return false;
  Coeff val=0;
  for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++){
    const int w=index_of_word[i][j][k];
    int t=(w>=0 && (mask&(1u<<w)))?-4:5;
    val+=Coeff(r[i])*r[j]*r[k]*t;
  }
  return val==0;
}
void tree(uint32_t mask,const Cone& c,const std::vector<uint8_t>& buf,size_t& pos,int depth){
  if(depth>24 || pos>=buf.size())throw std::runtime_error("bad tree");
  int v=buf[pos++];
  if(!v){
    if(!zero_models.count(mask))for(auto &r:c)if(zero(mask,r)){zero_models[mask]=r;break;}
    return;
  }
  int i=(v-1)/5,j=(v-1)%5;
  if(i>=j||j>=5)throw std::runtime_error("bad split");
  Cone l=c,r=c;
  for(int k=0;k<5;k++){l[i][k]+=c[j][k];r[j][k]=l[i][k];}
  tree(mask,l,buf,pos,depth+1);tree(mask,r,buf,pos,depth+1);
}
int main(int argc,char** argv){
  int bit=0;
  for(int i=0;i<5;i++)for(int j=i;j<5;j++)for(int k=j;k<5;k++){
    int w=(i!=k)?bit++:-1;
    std::array<int,3> a{i,j,k};
    do {index_of_word[a[0]][a[1]][a[2]]=w;}while(std::next_permutation(a.begin(),a.end()));
  }
  Cone base{};for(int j=0;j<5;j++)for(int i=0;i<=j;i++)base[j][i]=1;
  for(int f=1;f<argc;f++){
    Read r(argv[f]);std::string magic;for(int i=0;i<6;i++)magic+=char(r.get());
    if(magic!="FIVEv1")return 2;
    r.u32();r.u32();if(r.u32()>24)return 2;
    while(r.in.peek()!=EOF){
      const auto mask=r.u32(),n=r.u32();
      if(n){std::vector<uint8_t> b(n);for(auto &v:b)v=r.get();
        size_t p=0;tree(mask,base,b,p,0);if(p!=n)return 2;}
    }
  }
  for(const auto& [mask,r]:zero_models){std::cout<<mask;for(auto s:r)std::cout<<" "<<s;std::cout<<"\n";}
}