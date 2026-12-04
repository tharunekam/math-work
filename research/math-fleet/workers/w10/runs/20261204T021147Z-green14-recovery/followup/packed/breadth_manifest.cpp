// Reorder the previously checked rank stream into stable breadth-first order.
// No SAT choices are made here. Each decoded branch agrees with its raw hint.
#define main standalone_rank_checker
#include "../independent/tree_check.cpp"
#undef main
#include <array>
struct Breadth : Replay {
  using Replay::Replay;
  struct Node { unsigned char site, bitCount, content; };
  std::array<std::vector<Node>, 49> levels;
  std::vector<unsigned char> originalBits;
  void traverse(int depth,List queue) {
    if (depth==49) throw std::runtime_error("excess depth");
    if (!propagate(queue)) { levels[depth].push_back({0,0,0}); return; }
    unsigned long long start=bits; int site=readSplit(),val=0;
    for (auto j=start;j<bits;++j) val=2*val+((originalBits[j/8]>>(7-j%8))&1);
    levels[depth].push_back({(unsigned char)site,(unsigned char)(bits-start),(unsigned char)val});
    auto h=trail.size();traverse(depth+1,{site});rewind(h);traverse(depth+1,{-site});rewind(h);
  }
  void exportFiles(const char* reference,const char* prefix) {
    std::ifstream in(reference,std::ios::binary); originalBits.assign(std::istreambuf_iterator<char>(in),{});
    traverse(0,units);
    if (bits!=831407 || (medium&((1<<held)-1)) || ranked.peek()!=-1 || original.peek()!=-1) throw std::runtime_error("trailing DFS inputs");
    std::ofstream rank(std::string(prefix)+".rank",std::ios::binary), nodes(std::string(prefix)+".nodes",std::ios::binary);
    int byte=0,count=0; std::cout<<"["; bool first=true;
    for (int depth=0;depth<49;++depth) {
      if (levels[depth].empty()) continue;
      int splits=0;
      for (const auto& node:levels[depth]) {
        nodes.put(node.site); if (!node.site) continue; ++splits;
        for (int j=node.bitCount-1;j>=0;--j) {
          byte=2*byte+((node.content>>j)&1); if (++count==8) {rank.put(byte);byte=count=0;}
        }
      }
      if (!first) std::cout<<",";first=false;
      std::cout<<"{\"depth\":"<<depth<<",\"nodes\":"<<levels[depth].size()<<",\"splits\":"<<splits<<"}";
    }
    std::cout<<"]\n";if(count)rank.put(byte<<(8-count));
  }
};
int main(int argc,char**argv){if(argc!=5)return 2;Breadth b(argv[1],argv[2],argv[3]);b.exportFiles(argv[2],argv[4]);}
