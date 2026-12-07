#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using P=unsigned;using E=uint64_t;
int dot(int a,int b){int t=0;for(int k:{1,3,9})t+=(a/k%3)*(b/k%3);return t%3;}
int add(int a,int b){int t=0;for(int k:{1,3,9})t+=k*((a/k+b/k)%3);return t;}
int neg(int x){return add(x,x);}
struct Cut{
 int n,c,m;P slice;std::vector<int> pts;std::vector<std::pair<P,E>> lines,caps;
 std::array<std::vector<E>,4> packs;
 std::unordered_map<P,E> footprints;
 E footprint(P b){b&=slice;auto it=footprints.find(b);if(it!=footprints.end())return it->second;int k=0;E v=0;for(size_t i=0;i<pts.size();i++)for(size_t j=0;j<i;j++,k++)if((b>>pts[i]&1)&&(b>>pts[j]&1))v|=E(1)<<k;return footprints[b]=v;}
 void init(int normal,int val,P T){n=normal;c=val;slice=0;for(int p=0;p<27;p++)if((T>>p&1)&&dot(n,p)==c){slice|=1u<<p;pts.push_back(p);}m=pts.size();
  for(int a:pts)for(int b:pts)if(a<b)for(int d:pts)if(b<d){P tri=(1u<<a)|(1u<<b)|(1u<<d);if(!add(add(a,b),d))lines.push_back({tri,footprint(tri)});for(int f:pts)if(d<f){
   if(add(a,b)==add(d,f)||add(a,d)==add(b,f)||add(a,f)==add(b,d)){P B=tri|(1u<<f);caps.push_back({B,footprint(B)});}}}
  for(size_t i=0;i<caps.size();i++){auto a=caps[i].second;packs[1].push_back(a);for(size_t j=0;j<i;j++){auto b=caps[j].second;if(a&b)continue;packs[2].push_back(a|b);if(m==9)for(size_t k=0;k<j;k++){auto f=caps[k].second;if(!(f&(a|b)))packs[3].push_back(a|b|f);}}}
 }
 int capLimit(E blocked){for(int r=3;r>=1;r--)for(E e:packs[r])if(!(e&blocked))return r;return 0;}
 std::array<int,2> acceptable(const std::array<P,16>& blocks){
  int inside=1;E barred=0;for(auto b:blocks){inside+=!(b&~slice);barred|=footprint(b);}
  std::array<int,3> pointsLeft{};for(int i=0;i<3;i++)pointsLeft[i]=m-std::popcount(blocks[8+i]&slice);
  int maxcaps=capLimit(barred);std::array<int,2> yes{};
  for(int flag:{0,1}){int j=3*flag; // 0 or 3 light directions at this cut's infinity
   int total=m-3+(dot(n,1)==0)+flag+4*(c==0);
   int low=inside, high=inside+maxcaps;for(int rem:pointsLeft){low+=std::max(0,(rem-(10-j)+1)/2);if(j)high+=std::min(4,rem/2);}
   if(!j){ // each as-yet-unknown internal maximum host must be a whole affine triple.
     std::array<bool,8> attainable{};attainable[0]=true;for(auto [b,e]:lines)if(!(e&barred)){auto old=attainable;for(int k=0;k<3;k++)if(!(b&blocks[8+k]))for(int o=0;o<8;o++)if(old[o]&&!(o>>k&1))attainable[o|(1<<k)]=true;}
     int k=0;for(int h=0;h<8;h++)if(attainable[h])k=std::max(k,std::popcount(unsigned(h)));high+=k;
   }
   yes[flag]=low<=total&&(c==0||total<=high);
  }return yes;
 }
};
int main(){std::ios::sync_with_stdio(false);std::vector<int> normals;for(int i=1;i<27;i++)if(i<neg(i))normals.push_back(i);int orbit,last=-1;P T;std::vector<Cut>cuts;std::array<long long,13> success{};long long all=0;
 auto flush=[&](){if(last<0)return;std::cout<<last<<' '<<all;for(auto k:success)std::cout<<' '<<k;std::cout<<std::endl;};
 while(std::cin>>orbit>>T){std::array<P,16>b{};for(auto&v:b)std::cin>>v;if(last!=orbit){flush();last=orbit;success.fill(0);all=0;cuts.clear();for(int n:normals)for(int c:{0,1,2}){Cut o;o.init(n,c,T);cuts.push_back(std::move(o));}}
  int alive=(1<<13)-1;for(int h=0;h<39&&alive;h++){auto ok=cuts[h].acceptable(b);int L=1<<(h/3);alive&=((ok[0]?L:0)|(ok[1]?~L:0));}
  for(int k=0;k<13;k++)success[k]+=(alive>>k)&1;all++;
 }flush();
}
