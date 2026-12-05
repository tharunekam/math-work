#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

// An overlap graph on the blocks of the first design. A block of the second
// joins the (at most 15) first-design blocks containing its pairs.
constexpr int V=66, B=143, K=6;
using Block=std::array<int,K>;
using Design=std::array<Block,B>;
using P=std::array<int,V>;
using Source=std::array<Design,3>;
struct DSU {
    std::array<unsigned char,B> parent, size;
    DSU(){for(int i=0;i<B;i++){parent[i]=i;size[i]=1;}}
    int find(int a){while(parent[a]!=a){parent[a]=parent[parent[a]];a=parent[a];}return a;}
    void join(int i,int j){i=find(i);j=find(j);if(i==j)return;if(size[i]<size[j])std::swap(i,j);parent[j]=i;size[i]+=size[j];}
};
struct Counts {std::uint64_t supports=0, tries=0, useful=0, generated=0; int max_components=0;};
bool verify(const Design& d) {
    std::array<std::array<int,V>,V> pair{};
    for(auto line:d){
        for(int j=0;j<K;j++){
            if(line[j]<0||line[j]>=V||(j&&line[j]<=line[j-1]))return false;
            for(int h=0;h<j;h++) ++pair[line[h]][line[j]];
        }
    }
    for(int a=0;a<V;a++)for(int b=a+1;b<V;b++)if(pair[a][b]!=1)return false;
    return true;
}
int rotate(int x,int z){return x==0?0:1+((x-1)/13)*13+((x-1)%13+z)%13;}
bool least_rotation(const std::vector<int>& s) {
    std::vector<int> t=s;
    for(int z=1;z<13;z++){
        for(unsigned i=0;i<s.size();i++)t[i]=rotate(s[i],z);
        std::sort(t.begin(),t.end()); if(t<s)return false;
    }
    return true;
}
struct Census {
 const Design &A,&D;int ai,di,size;const std::string path;
 std::array<std::array<int,V>,V> pair{};
 std::vector<std::vector<int>> perms;Counts counts;std::set<Design> saved;
 Census(const Design& first,const Design& second,int a,int d,int m,std::string folder):
 A(first),D(second),ai(a),di(d),size(m),path(folder){
  std::vector<int> q(m);std::iota(q.begin(),q.end(),0);
  do {bool fixed=false;for(int z=0;z<m;++z)if(q[z]==z)fixed=true;if(!fixed)perms.push_back(q);}
  while(std::next_permutation(q.begin(),q.end()));
  for(int i=0;i<B;++i)for(int h=0;h<K;++h)for(int j=h+1;j<K;++j)pair[A[i][h]][A[i][j]]=pair[A[i][j]][A[i][h]]=i;
 }
 int merge(DSU& ds,const Block& b)const{
  int first=pair[b[0]][b[1]];
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)ds.join(first,pair[b[i]][b[j]]);
  return first;
 }
 void test(const std::vector<int>& s){
  if(!least_rotation(s))return;
  ++counts.supports; P p;std::iota(p.begin(),p.end(),0);
  std::array<bool,V> move{};for(int x:s)move[x]=true;
  std::vector<int> changed;DSU base;
  for(int i=0;i<B;++i){bool hit=false;for(auto x:D[i])hit|=move[x];if(hit)changed.push_back(i);else merge(base,D[i]);}
  for(const auto& order:perms){
   ++counts.tries;for(unsigned j=0;j<s.size();j++)p[s[j]]=s[order[j]];
   DSU ds=base;
   for(int i:changed){Block b=D[i];for(auto& x:b)x=p[x];merge(ds,b);}
   std::vector<int> parts;for(int i=0;i<B;i++)if(ds.find(i)==i&&ds.size[i]>1)parts.push_back(i);
   counts.max_components=std::max((int)parts.size(),counts.max_components);
   if(parts.size()<2)continue;
   ++counts.useful;
   // Classify all positive components, independently of counts.  A pair of
   // disjoint transpositions on one block splits into the two separate
   // one-transposition relabelings.  Abort if any other trade occurs.
   if (s.size()!=4 || ai!=di || parts.size()!=2)
     throw std::logic_error("new trade outside the classified cases");
   if (!std::all_of(s.begin(),s.end(),[&](auto x){ return p[p[x]]==x; }))
     throw std::logic_error("trade is not a product of transpositions");
   const auto& line=A[pair[s[0]][s[1]]];
   if (!std::includes(line.begin(),line.end(),s.begin(),s.end()))
     throw std::logic_error("support is not collinear");
   std::set<Design> expected;
   for (int x:s) if (x<p[x]) {
     Design equivalent=A;
     for(auto& block:equivalent){
       for(int& z:block) if(z==x)z=p[x];else if(z==p[x])z=x;
       std::sort(block.begin(),block.end());
     }
     std::sort(equivalent.begin(),equivalent.end());expected.insert(equivalent);
   }
   for(int comp:parts){
    // Each nontrivial component individually yields one mixed design.
    Design mix;int n=0;for(int i=0;i<B;i++)if(ds.find(i)!=comp)mix[n++]=A[i];
    for(Block b:D){for(int& x:b)x=p[x];if(ds.find(pair[b[0]][b[1]])==comp){
      std::sort(b.begin(),b.end());mix[n++]=b;}}
    if(n!=B||!verify(mix))throw std::logic_error("invalid trade");
    std::sort(mix.begin(),mix.end());
    if(!expected.erase(mix))throw std::logic_error("candidate is a new isomorphism type");
    ++counts.generated;
    if(saved.size()<12 && saved.insert(mix).second){
     std::ofstream out(path+"/mix-"+std::to_string(ai+1)+"-"+std::to_string(di+1)+"-"+std::to_string(size)+"-"+std::to_string(saved.size())+".txt");
     for(auto b:mix){for(auto x:b)out<<x+1<<' ';out<<'\n';}
    }
   }
  }
 }
 void subsets(std::vector<int>& s,int first){
  if((int)s.size()==size){test(s);return;}
  for(int x=first;x<=V-(size-(int)s.size());++x){s.push_back(x);subsets(s,x+1);s.pop_back();}
 }
};
int main(int argc,char** argv){
 if(argc!=4)return 2;
 int size=std::stoi(argv[1]);if(size!=0&&size!=2&&size!=3&&size!=4)return 2;
 Source d;for(auto &design:d){for(auto &block:design){for(auto &x:block){if(!(std::cin>>x))return 2;--x;}std::sort(block.begin(),block.end());}
  if(!verify(design))return 3;
  std::set<Block> blocks(design.begin(),design.end());
  for(Block b:design){for(int&x:b)x=rotate(x,1);std::sort(b.begin(),b.end());if(!blocks.count(b))return 4;}}
 for(int a=0;a<3;a++)for(int b=a;b<3;b++){
  if(std::string(argv[2])=="same"&&a!=b)continue;
  if(std::string(argv[2])=="different"&&a==b)continue;
  Census c(d[a],d[b],a,b,size,argv[3]);std::vector<int>s;c.subsets(s,0);
  auto t=c.counts;
  std::cout<<"{\"first\":"<<a+1<<",\"second\":"<<b+1<<",\"moved\":"<<size<<",\"representatives\":"<<t.supports
  <<",\"permutations_tested\":"<<t.tries<<",\"proper_trades\":"<<t.useful<<",\"individual_products\":"
  <<t.generated<<",\"maximum_nontrivial_components\":"<<t.max_components<<"}"<<std::endl;
 }
}
