#include <algorithm>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Bits=std::uint64_t;
using Lengths=std::bitset<337>;
#include <unordered_map>
#include <unordered_set>
#include <array>
struct TopCatalogue {
 using Mask=std::uint64_t;
 struct Node {int bit,lo,hi;};std::vector<Node> nodes={{-1,0,0},{-1,1,1}};
 std::array<std::unordered_map<Mask,int>,64> intern;
 int root=1;
 // Split a sorted interval of *exact label sets*. A skipped variable means no
 // set in the interval contains it, and so cannot accommodate a forced tile.
 int build(std::vector<Mask>& p,int at,int end,int idx){
  if(at==end)return 0;if(idx<0)return 1;
  const Mask bit=Mask(1)<<idx;int mid=at;
  while(mid<end&&(p[mid]&bit)==0)++mid;
  int lo=build(p,at,mid,idx-1),hi=build(p,mid,end,idx-1);
  if(!hi)return lo;Mask key=(Mask(lo)<<32)|Mask(hi);
  auto [it,inserted]=intern[idx].emplace(key,nodes.size());
  if(inserted)nodes.push_back({idx,lo,hi});return it->second;
 }
 void load(const char* file,int n){
  std::ifstream input(file,std::ios::binary);if(!input)throw std::runtime_error("open top catalogue");
  std::unordered_set<Mask> seen;Mask a,b;
  while(input.read(reinterpret_cast<char*>(&a),8)){if(!input.read(reinterpret_cast<char*>(&b),8))throw std::runtime_error("truncated top catalogue");seen.insert(a);}
  std::vector<Mask> p(seen.begin(),seen.end());std::sort(p.begin(),p.end());
  root=build(p,0,p.size(),n-1);
  std::cerr<<"top_sets "<<p.size()<<" dag_nodes "<<nodes.size()<<'\n';
 }
 bool available(int idx,Mask allowed,Mask required)const{
  if(idx<2)return idx==1&&!required;auto [i,lo,hi]=nodes[idx];Mask b=Mask(1)<<i;
  if(required>=(b<<1))return false; // forced tile at a skipped bit
  if(required&b)return available(hi,allowed,required^b);
  if((allowed&b)&&available(hi,allowed,required))return true;
  return available(lo,allowed,required);
 }
 struct CacheEntry{Mask allowed=~Mask(0),required=0;bool result=false;};
 std::array<CacheEntry,16384> cache{};
 bool viable(Mask allowed,Mask required){
  auto k=(allowed*0x9e3779b97f4a7c15ull)^(required*0xd1b54a32d192ed03ull);auto &e=cache[k>>50];
  if(e.allowed==allowed&&e.required==required)return e.result;
  e.allowed=allowed;e.required=required;e.result=available(root,allowed,required);return e.result;
 }
};
struct Filter {
 TopCatalogue tops; bool useTops=false; Bits fixedTop=0; std::uint64_t rejectedCatalogue=0;
 int side, depthLimit, workLimit, boundaryMinimum, n, mid;
 std::vector<int> k, releases;
 std::vector<Lengths> lower, upper;
 std::vector<std::vector<std::uint64_t>> rootCounts;
 std::ofstream output;
 Bits all, halfMask;
 std::uint64_t roots=0, kept=0, work=0, bounded=0;
 int rootWork=0; Bits topAllowed=0; int topMinimum=1;
 bool cut=false;

 explicit Filter(const char *path):output(path,std::ios::binary) {}
 void setup() {
  std::cin>>side>>depthLimit>>workLimit>>boundaryMinimum>>n;
  if(side<1||side>336||n<2||n>40||depthLimit<1||workLimit<1)throw std::runtime_error("invalid parameters");
  k.resize(n);for(auto& x:k)std::cin>>x;std::sort(k.begin(),k.end());
  if(std::adjacent_find(k.begin(),k.end())!=k.end()||k.front()<1)throw std::runtime_error("repeated label");
  int area=0;for(int v:k)area+=v*(v+1);if(area!=side*side)throw std::runtime_error("area");
  releases.resize(side+1);
  mid=n/2;halfMask=(Bits(1)<<mid)-1;all=(Bits(1)<<n)-1;
  for(int i=0;i<n;++i)if(k[i]>=topMinimum)topAllowed|=Bits(1)<<i;
  makeHalf(lower,0,mid,false);makeHalf(upper,mid,n,true);
  rootCounts.assign(n+1,std::vector<std::uint64_t>(side+1));rootCounts[n][0]=1;
  for(int i=n-1;i>=0;--i)for(int d=0;d<=side;++d){
   auto total=rootCounts[i+1][d];
   if(k[i]>=boundaryMinimum&&k[i]<=d)total+=rootCounts[i+1][d-k[i]];
   if(k[i]>=boundaryMinimum&&i+1<n&&k[i]<d)total+=rootCounts[i+1][d-k[i]-1];
   rootCounts[i][d]=total;
  }
 }
 void makeHalf(std::vector<Lengths>& target,int start,int end,bool reverse) {
  target.resize(std::size_t(1)<<(end-start));target[0].set(reverse?side:0);
  for(std::size_t mask=1;mask<target.size();++mask) {
   const auto lsb=mask&-mask;const int i=start+std::countr_zero(lsb);
   const auto& previous=target[mask^lsb];auto choices=previous;
   if(reverse){choices|=previous>>k[i];if(i+1<n)choices|=previous>>(k[i]+1);}
   else{choices|=previous<<k[i];if(i+1<n)choices|=previous<<(k[i]+1);}
   target[mask]=choices;
  }
 }
 bool reaches(Bits mask,int width)const {
  return width>=0&&width<=side&&(lower[mask&halfMask]&(upper[mask>>mid]>>(side-width))).any();
 }
 bool possible(int previous,Bits remaining,int depth) {
  ++rootWork;++work;
  int y=previous+1;while(y<side&&!releases[y])++y;
  if(y==side)return remaining==0&&releases[side]==side;
  if(!remaining || !reaches(remaining&topAllowed,side-releases[side]))return false;
  const int largest=std::bit_width(remaining)-1;
  if(y+k[largest]+(largest==n-1)>side)return false;
  if(useTops&&!tops.viable((remaining|fixedTop)&topAllowed,fixedTop)){++rejectedCatalogue;return false;}
  int need=0;
  for(int t=y;t<side;t++)if(releases[t]){need+=releases[t];if(!reaches(remaining,need))return false;}
  if(depth>=depthLimit)return true;
  if(rootWork>=workLimit){cut=true;return true;}
  return fill(y,releases[y],remaining,remaining,depth);
 }
 bool fill(int y,int width,Bits remaining,Bits choices,int depth) {
  if(width==0)return possible(y,remaining,depth+1);
  if(!reaches(choices,width))return false;
  for(Bits left=choices;left;left&=left-1){
   const auto bit=left&-left;const int i=std::countr_zero(bit);
   if(k[i]>width)break;
   for(int w=k[i];w<=k[i]+(i+1<n);++w){const int h=2*k[i]+1-w;
    if(w>width||y+h>side||(y+h==side && k[i]<topMinimum))continue;
    releases[y+h]+=w;if(y+h==side)fixedTop^=bit;
    bool found=fill(y,width-w,remaining^bit,left^bit,depth);
    releases[y+h]-=w;if(y+h==side)fixedTop^=bit;if(found)return true;
   }
  }return false;
 }
 void boundaries(int start,int gap,Bits selected,Bits flips){
  if(!gap){
   roots++;rootWork=0;cut=false;
   if(possible(0,all^selected,0)){kept++;bounded+=cut;output.write(reinterpret_cast<const char*>(&selected),8);output.write(reinterpret_cast<const char*>(&flips),8);}
   return;
  }
  for(int i=start;i<n;i++){
   if(k[i]<boundaryMinimum)continue;
   if(k[i]>gap)break;
   const Bits b=Bits(1)<<i;
   for(int w=k[i];w<=k[i]+(i+1<n);w++) {
    if(w>gap||!rootCounts[i+1][gap-w])continue;
    const int h=2*k[i]+1-w;
    releases[h]+=w;
    boundaries(i+1,gap-w,selected|b,flips|(w!=k[i]?b:0));
    releases[h]-=w;
   }
  }
 }
 std::uint64_t rank(Bits selected,Bits flips) const {
  std::uint64_t offset=0;int gap=side,start=0;
  while(selected){const auto b=selected&-selected;const int idx=std::countr_zero(b);
   for(int i=start;i<idx;i++)if(k[i]>=boundaryMinimum)for(int w=k[i];w<=k[i]+(i+1<n);w++)if(w<=gap)offset+=rootCounts[i+1][gap-w];
   if(flips&b)offset+=rootCounts[idx+1][gap-k[idx]];gap-=k[idx]+bool(flips&b);start=idx+1;selected^=b;
  }
  if(gap)throw std::runtime_error("invalid boundary");return offset;
 }
 void readFront(const char *input,std::uint64_t threshold) {
  std::ifstream in(input,std::ios::binary);if(!in)throw std::runtime_error("open input");
  Bits a,b;std::uint64_t skipped=0;
  while(in.read(reinterpret_cast<char*>(&a),8)){if(!in.read(reinterpret_cast<char*>(&b),8))throw std::runtime_error("truncated boundary");
   if(rank(a,b)<threshold){++skipped;continue;} std::fill(releases.begin(),releases.end(),0);roots++;rootWork=0;cut=false;
   for(Bits left=a;left;left&=left-1){auto bit=left&-left;int i=std::countr_zero(bit);int w=k[i]+bool(b&bit);releases[2*k[i]+1-w]+=w;}
   if(possible(0,all^a,0)){kept++;bounded+=cut;output.write(reinterpret_cast<const char*>(&a),8);output.write(reinterpret_cast<const char*>(&b),8);}
  }
  std::cout<<"skipped "<<skipped<<" ";
 }
};
int main(int argc,char **argv){
 if(argc!=2 && argc!=5 && argc!=6)return 2;Filter f(argv[1]);if(argc>=5)f.topMinimum=std::stoi(argv[4]);f.setup();if(argc==6){f.tops.load(argv[5],f.n);f.useTops=true;}if(argc>=5)f.readFront(argv[2],std::stoull(argv[3]));else { f.boundaries(0,f.side,0,0);if(f.roots!=f.rootCounts[0][f.side])throw std::runtime_error("root count mismatch"); }
 std::cout<<"catalogue_rejections "<<f.rejectedCatalogue<<" roots "<<f.roots<<" kept "<<f.kept<<" bounded "<<f.bounded<<" work "<<f.work<<'\n';
}
