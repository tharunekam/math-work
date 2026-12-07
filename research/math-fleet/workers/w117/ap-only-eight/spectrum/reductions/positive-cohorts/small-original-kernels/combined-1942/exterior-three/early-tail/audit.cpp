/* Reconstruct every DFS child of each source ordinal and return every open signed suffix. */
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <sstream>
#include <string>
#include <vector>
using Bits=std::array<std::uint64_t,5>;
static constexpr int n=278;
static std::vector<std::vector<int>> pos;
static Bits pairs[n+1],units;
struct TripleEnds{unsigned char size=0;std::array<short,3> cell{};};
static TripleEnds thirds[n+1][n+1];
static std::vector<int> red,suffix;
static std::vector<std::vector<int>> gaps;
static std::ifstream tape;
static std::uint64_t nodes,conflicts,forced,branch;
static void ensure(bool c,const char* m){if(!c)throw std::runtime_error(m);}
static void mark(Bits& b,int i){b[i/64]|=std::uint64_t(1)<<(i%64);}
static bool has(const Bits& b,int i){return (b[i/64]>>(i%64))&1;}
static Bits extend(Bits old,int x){
 ensure(!has(old,x),"inconsistent red");for(int i=0;i<5;i++)old[i]|=pairs[x][i];
 for(int y:red){auto const& t=thirds[x][y];for(int j=0;j<t.size;j++)mark(old,t.cell[j]);}
 return old;
}
static void walk(Bits b,Bits r){
 int lo=tape.get();if(lo==EOF){ensure(tape.eof(),"tape read");gaps.push_back(suffix);return;}
 int hi=tape.get();ensure(hi!=EOF,"partial word");int i=lo+256*hi-1;ensure(i>=0&&i<(int)pos.size(),"bad positive-row ordinal");
 nodes++;int k=0;auto len=suffix.size();
 for(int x:pos[i])ensure(!has(r,x),"row previously satisfied");
 for(int x:pos[i]){
  if(has(b,x))continue;
  k++;Bits child=extend(b,x),rr=r;mark(rr,x);red.push_back(x);suffix.push_back(x);
  walk(child,rr);red.pop_back();suffix.back()=-x;mark(b,x);
 }
 suffix.resize(len);if(k==0)conflicts++;else if(k==1)forced++;else branch++;
}
static void formula(const char* f){
 std::ifstream in(f);std::string line;std::getline(in,line);ensure(line=="p cnf 278 21602","input header");int cnt=0;
 while(std::getline(in,line)){std::istringstream ss(line);std::vector<int> row;int x;while(ss>>x&&x){ensure(std::abs(x)<=n,"variable out of range");row.push_back(x);}
  ensure(!row.empty()&&x==0,"row truncated");cnt++;
  if(row.front()>0){ensure(row.size()==17||row.size()==15,"positive width");for(int a:row)ensure(a>0,"mixed");pos.push_back(row);continue;}
  for(int& a:row){ensure(a<0,"mixed");a=-a;}auto const& a=row;
  if(a.size()==1)mark(units,a[0]);else if(a.size()==2){mark(pairs[a[0]],a[1]);mark(pairs[a[1]],a[0]);}
  else {ensure(a.size()==3,"negative width");for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){auto& t=thirds[a[i]][a[j]];ensure(t.size<3,"extra completion");t.cell[t.size++]=a[3-i-j];}}
 }
 ensure(cnt==21602&&pos.size()==2279,"formula inventory");
}
int main(int argc,char** argv){
 ensure(argc>=3,"usage: audit original.cnf proof.u16 [signed guard ...]");formula(argv[1]);tape.open(argv[2],std::ios::binary);ensure(tape.is_open(),"input tape");
 Bits b=units,r{};std::vector<int> initial;
 for(int k=3;k<argc;k++){int x=std::stoi(argv[k]);ensure(x&&std::abs(x)<=n,"outside guard");if(x<0)mark(b,-x);else initial.push_back(x);}
 for(int x:initial){ensure(!has(r,x),"duplicate seed");b=extend(b,x);red.push_back(x);mark(r,x);}
 walk(b,r);ensure(tape.peek()==EOF,"surplus tape word");
 std::cout<<"{\"nodes\":"<<nodes<<",\"conflicts\":"<<conflicts<<",\"forced\":"<<forced<<",\"branch\":"<<branch<<",\"open\":[";
 for(size_t i=0;i<gaps.size();i++){if(i)std::cout<<',';std::cout<<'[';for(size_t j=0;j<gaps[i].size();j++){if(j)std::cout<<',';std::cout<<gaps[i][j];}std::cout<<']';}
 std::cout<<"]}\n";
}
