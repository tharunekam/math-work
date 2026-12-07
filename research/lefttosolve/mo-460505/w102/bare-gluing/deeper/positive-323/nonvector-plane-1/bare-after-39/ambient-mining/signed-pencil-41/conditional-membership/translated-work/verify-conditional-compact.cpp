// Read a candidate closure forest and exhaust its signed lines and translated common triples.
// All inputs and outputs are scoped to one fixed 2,187-point partial Steiner system.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
namespace {
constexpr int N=2187, F=3481, M=N*F;
using Edge=std::array<std::uint16_t,6>;
using List=std::vector<int>;
using Claim=std::pair<int,int>;
using Triple=std::array<int,3>;
std::array<std::array<int,81>,81> low{};
std::array<int,N> opposite{};
void require(bool value,const char*message){if(!value)throw std::runtime_error(message);}
int plus(int x,int y){return low[x%81][y%81]+81*low[x/81][y/81];}
int sub(int x,int y){return plus(x,opposite[y]);}
int axis(int x,int y){int v=sub(x,y);return std::min(v,opposite[v]);}
void arithmetic(){
 for(int i=0;i<81;++i)for(int j=0;j<81;++j){
  int x=i,y=j,m=1;
  while(x||y){low[i][j]+=m*((x%3+y%3)%3);x/=3;y/=3;m*=3;}
 }
 for(int i=0;i<N;++i)opposite[i]=plus(i,i);
}
template<class T>std::vector<T> file(const std::string&name){
 std::ifstream in(name,std::ios::binary|std::ios::ate);require(bool(in),"cannot open input");
 auto size=in.tellg();require(size>=0&&size%sizeof(T)==0,"invalid binary length");
 std::vector<T> data(size/sizeof(T));in.seekg(0);in.read(reinterpret_cast<char*>(data.data()),size);
 require(bool(in),"truncated input");return data;
}
struct Input{
 std::vector<std::uint32_t> labels=file<std::uint32_t>("export.groups");
 std::vector<std::uint8_t> kind=std::vector<std::uint8_t>(M);
 List inside,original_directions;
 std::array<int,N> sums;
 Input(){
  auto flags=file<std::uint8_t>("physical-6118.bin");
  require(flags.size()==M&&labels.size()==M,"input dimensions");
  for(int i=0;i<M;++i){
   require(labels[i]<M&&flags[i]<=2,"bad incidence");kind[labels[i]]|=flags[i];
   require(kind[labels[i]]!=3,"inconsistent baseline");if(flags[i]==1)inside.push_back(i);
  }
  require(inside.size()==18225,"bare positive count");
  std::ifstream in("native-initial.txt");sums.fill(-1);int d,t;
  while(in>>d>>t){require(d>0&&d<N&&t>=0&&t<N&&sums[d]<0,"bad sign");sums[d]=t;original_directions.push_back(d);}
  require(original_directions.size()==109,"expected original signs");
 }
};
struct Closure{
 const Input& base;int t;
 std::vector<int> parent=std::vector<int>(M,-1);
 std::vector<std::uint8_t> state, pending=std::vector<std::uint8_t>(M);
 std::array<int,N> signed_sum;List added,arms,dirs;
 std::vector<List> rows=std::vector<List>(F), fresh=std::vector<List>(F);
 std::size_t join_count=0, comparisons=0;
 Closure(const Input& input,int total):base(input),t(total),state(input.kind),signed_sum(input.sums){
  require(t>=0&&t<N,"signed argument range");int z=sub(t,41);
  std::set<int> dir{axis(0,41),axis(41,z),axis(z,0)};
  for(int d:dir){require(signed_sum[d]<0||signed_sum[d]==t,"signed overlap");arms.push_back(d);signed_sum[d]=t;}
  for(int d=0;d<N;++d)if(signed_sum[d]>=0)dirs.push_back(d);
 }
 int root(int x){
  int r=x;while(parent[r]>=0)r=parent[r];
  while(x!=r){int older=parent[x];parent[x]=r;x=older;}return r;
 }
 int flag(int cell){return state[root(base.labels[cell])];}
 void lines(){
  auto trace=file<Edge>("trace-"+std::to_string(t)+".bin");join_count=trace.size();
  for(auto line:trace){
   auto [f,x,y,z,d,s]=line;
   require(f<F&&x<N&&y<N&&z<N&&x!=y&&y!=z&&x!=z,"edge points");
   require(flag(f*N+x)==1&&axis(x,y)==d&&signed_sum[d]==s&&signed_sum[axis(x,z)]==s,"unproved signed premise");
   require(plus(x,plus(y,z))==s,"signed line arithmetic");
   int b=base.labels[f*N+y],c=base.labels[f*N+z];pending[b]=pending[c]=1;
   int u=root(b),v=root(c);require(u!=v,"edge did not merge components");
   if(parent[u]>parent[v])std::swap(u,v);
   parent[u]+=parent[v];parent[v]=u;state[u]|=state[v];require(state[u]!=3,"opposite incidences");
  }
  for(int k=0;k<M;++k)if(pending[k])pending[k]=!base.kind[k]&&state[root(k)]==1;
  for(int c=0;c<M;++c)if(pending[base.labels[c]]){added.push_back(c);fresh[c/N].push_back(c%N);}
  auto expected=file<std::uint32_t>("points-"+std::to_string(t)+".bin");
  std::sort(expected.begin(),expected.end());
  require(expected.size()==added.size()&&std::equal(added.begin(),added.end(),expected.begin()),"incomplete additional incidences");
  for(int c:base.inside)rows[c/N].push_back(c%N);
  for(int c:added)rows[c/N].push_back(c%N);
  for(auto&row:rows)std::sort(row.begin(),row.end());
  auto saturated=[&](int cell,const List& ds){
   int f=cell/N,x=cell%N;require(flag(cell)==1,"unestablished anchor");
   for(int d:ds)for(int v:{d,opposite[d]}){
    int y=plus(x,v),z=sub(signed_sum[d],plus(x,y));if(y>=z)continue;++comparisons;
    require(root(base.labels[f*N+y])==root(base.labels[f*N+z]),"missing fixed-point line");
   }
  };
  for(int c:base.inside)saturated(c,arms);
  for(int c:added)saturated(c,dirs);
 }
 template<class Range>static void list(std::ostream&o,const Range&xs){
  o<<'[';bool first=true;for(auto x:xs){if(!first)o<<',';first=false;o<<x;}o<<']';
 }
 void write(const std::string&terminal="",const std::set<Claim>&claims={}){
  std::ofstream out("verified-root-"+std::to_string(t)+".json");
  out<<"{\"assumption\":[41,"<<t<<"],";
  if(terminal.empty())out<<"\"open\":true,";
  else{
   out<<"\"translated_planes\":"<<terminal<<",\"required_claims\":[";bool first=true;
   for(auto [k,v]:claims){if(!first)out<<',';first=false;out<<'['<<k<<','<<v<<']';}out<<"],";
  }
  out<<"\"full_merges\":"<<join_count<<",\"additional_members\":"<<added.size()<<"}\n";
  require(bool(out),"result write");
  std::cout<<t<<' '<<(terminal.empty()?"open":"excluded")<<" joins "<<join_count<<" new "<<added.size()<<" saturation "<<comparisons<<std::endl;
 }
 bool pair(int f,int g,int shift){
  const auto&A=rows[f];List B,shared,L,R;
  for(int x:rows[g])B.push_back(plus(x,shift));std::sort(B.begin(),B.end());
  std::set_intersection(A.begin(),A.end(),B.begin(),B.end(),std::back_inserter(shared));
  require(shared.size()>=3,"bad triangle index");
  std::string because;List points;
  if(shared.size()>=4){because="four-shared";points.assign(shared.begin(),shared.begin()+4);}
  else for(int i=0;i<3&&because.empty();++i)for(int j=i+1;j<3;++j){
   int x=shared[i],y=shared[j],z=shared[3-i-j],s=signed_sum[axis(x,y)];
   if(s>=0&&s!=plus(x,plus(y,z))){because="noncollinear";points={x,y,z};break;}
  }
  if(because.empty())return false;
  std::set_difference(A.begin(),A.end(),B.begin(),B.end(),std::back_inserter(L));
  std::set_difference(B.begin(),B.end(),A.begin(),A.end(),std::back_inserter(R));
  auto left=[&](int x){return f*N+x;};auto right=[&](int x){return g*N+sub(x,shift);};
  std::set<Claim> claims;for(int x:points){claims.emplace(left(x),1);claims.emplace(right(x),1);}
  std::string how;List argument;
  for(int x:L)if(flag(right(x))==2){how="outside-right";argument={x};claims.emplace(left(x),1);claims.emplace(right(x),2);break;}
  if(how.empty())for(int x:R)if(flag(left(x))==2){how="outside-left";argument={x};claims.emplace(left(x),2);claims.emplace(right(x),1);break;}
  if(how.empty()&&A.size()+R.size()>=28){
   how="capacity";std::set_union(A.begin(),A.end(),B.begin(),B.end(),std::back_inserter(argument));argument.resize(28);
   for(int x:argument)claims.emplace(std::binary_search(A.begin(),A.end(),x)?left(x):right(x),1);
  }
  if(how.empty())return false;
  std::ostringstream receipt;
  receipt<<"{\"left\":"<<f<<",\"right\":"<<g<<",\"translation\":"<<shift<<",\"shared\":";
  list(receipt,points);receipt<<",\"equality_reason\":\""<<because<<"\",\"contradiction\":[\""<<how<<"\",";
  if(how=="capacity")list(receipt,argument);else receipt<<argument.front();receipt<<"]}";
  write(receipt.str(),claims);return true;
 }
 void translate(){
  auto key=[](int x,int y,int z){int a=sub(y,x),b=sub(z,x);if(b<a)std::swap(a,b);return a*N+b;};
  std::unordered_map<int,List> lookup;
  for(int f=0;f<F;++f){auto&A=rows[f];for(int i=0;i<(int)A.size();++i)for(int j=i+1;j<(int)A.size();++j)for(int k=j+1;k<(int)A.size();++k){
   int a=A[i],b=A[j],c=A[k];lookup[key(a,b,c)].push_back(f*N+a);lookup[key(b,c,a)].push_back(f*N+b);lookup[key(c,a,b)].push_back(f*N+c);
  }}
  for(int f=0;f<F;++f){
   std::unordered_set<int> touched;const auto&A=rows[f];
   for(int a:fresh[f])for(int i=0;i<(int)A.size();++i)for(int j=i+1;j<(int)A.size();++j){
    int b=A[i],c=A[j];if(a==b||a==c)continue;
    for(int off:lookup[key(a,b,c)]){int g=off/N,s=sub(a,off%N);if(g==f&&s==0)continue;
     if(touched.insert(g*N+s).second&&pair(f,g,s))return;
    }
   }
  }
  write();
 }
};
}
int main(int argc,char**argv){
 arithmetic();Input data;
 for(int i=1;i<argc;++i){Closure casework(data,std::stoi(argv[i]));casework.lines();casework.translate();}
}
