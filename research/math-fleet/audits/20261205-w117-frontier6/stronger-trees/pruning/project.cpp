#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
struct Tape {
 std::vector<unsigned short> data, output;
 std::vector<unsigned> start;
 std::array<unsigned,279> flags{};
 std::array<unsigned long,3> cuts{},removed{};
 std::array<unsigned long,64> depths{};
 unsigned next = 0, enabled=0;
 unsigned visit(unsigned node,unsigned red,unsigned depth){
  const unsigned scope = ((red&15)==15 && (enabled&1))?1:((red&496)==496 && (enabled&2))?2:0;
  if(scope){
   ++cuts[scope]; removed[scope]+=(node-start[node]+2)/2; ++depths.at(depth); output.push_back(278+scope);return 1;
  }
  unsigned v=data[node];
  if(!v){output.push_back(0);return 1;}
  unsigned no=node-1,yes=start[no]-1;
  unsigned a=visit(yes,red|flags[v],depth+1),b=visit(no,red,depth+1);output.push_back(v);return a+b;
 }
 void run(const char* name,const char* target,unsigned mask){
  enabled=mask;unsigned j=0;for(auto v:{202,240,217,234,185,212,215,222,238})flags[v]=1u<<j++;
  std::ifstream f(name,std::ios::binary);int a,b;
  while((a=f.get())!=EOF){b=f.get();if(b==EOF)throw std::runtime_error("truncated");unsigned v=a+(b<<8);unsigned i=data.size();data.push_back(v);if(v>278)throw std::runtime_error("bad row");start.push_back(v?start.at(start.at(i-1)-1):i);}
  if(start.back()!=0)throw std::runtime_error("not a tree");
  unsigned leaves=visit(data.size()-1,0,0);if(output.size()!=2ull*leaves-1)throw std::runtime_error("wrong tree size");
  std::ofstream g(target,std::ios::binary);for(auto op:output){g.put(op&255);g.put(op>>8);}
  std::cout<<"{\"operations\":"<<output.size()<<",\"new_leaves\":"<<leaves<<",\"four_red_lemma_uses\":"<<cuts[1]<<",\"five_red_lemma_uses\":"<<cuts[2]<<",\"four_red_original_terminals_replaced\":"<<removed[1]<<",\"five_red_original_terminals_replaced\":"<<removed[2]<<",\"original_terminals\":"<<(data.size()+1)/2<<"}\n";
 }
};
int main(int argc,char** argv){if(argc!=4)return 2;Tape t;t.run(argv[1],argv[2],std::stoul(argv[3]));}
