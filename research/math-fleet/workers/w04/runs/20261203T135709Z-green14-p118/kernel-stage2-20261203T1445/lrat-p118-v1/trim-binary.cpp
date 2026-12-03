#include <zlib.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Id = uint32_t;
using Bytes = std::vector<unsigned char>;
using Clause = std::vector<int16_t>;
namespace fs = std::filesystem;
constexpr Id originalCount = 13374;
constexpr Id finalId = 5106329;
constexpr size_t blockTarget = 4 * 1024 * 1024;
void require(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }

class Reader {
  gzFile file;
  std::array<unsigned char, 1<<17> buf;
  int pos = 0, end = 0;
public:
  Reader(const fs::path& path) {
    file = gzopen(path.c_str(), "rb");
    require(file, "cannot open binary certificate");
    gzbuffer(file, 1 << 18);
  }
  int byte() {
    if (pos == end) {
      end = gzread(file, buf.data(), buf.size());
      pos = 0;
      require(end >= 0, "corrupt gzip input");
      if (!end) return -1;
    }
    return buf[pos++];
  }
  int sint() {
    unsigned n = 0;
    for (int shift = 0; shift < 29; shift += 7) {
      int b = byte(); require(b >= 0, "truncated varint");
      n |= unsigned(b & 127) << shift;
      if (b < 128) return (n & 1) ? -int(n >> 1) : int(n >> 1);
    }
    throw std::runtime_error("oversized varint");
  }
  ~Reader() { gzclose(file); }
};

void appendUInt(Bytes& out, unsigned n) {
  while (n >= 128) { out.push_back((n & 127) | 128); n >>= 7; }
  out.push_back(n);
}
void appendSInt(Bytes& out, int n) { appendUInt(out, 2u*unsigned(std::abs(n))+(n<0)); }
unsigned readUInt(const Bytes& buf, size_t& p, size_t end) {
  unsigned n=0;
  for(int shift=0; shift<29; shift+=7) {
    require(p < end, "truncated block varint");
    auto b=buf[p++]; n|=unsigned(b&127)<<shift;
    if(b<128)return n;
  }
  throw std::runtime_error("block varint overflow");
}

template<typename Addition>
void scan(const fs::path& path, Addition add) {
  Reader input(path);
  Clause clause;
  std::vector<Id> hints;
  Id last=originalCount;
  unsigned empties=0;
  for (int op; (op=input.byte())>=0;) {
    if (op=='d') { while(int d=input.sint())require(d>0 && Id(d)<=last, "invalid deletion ID"); continue; }
    require(op=='a', "invalid opcode");
    int id=input.sint();
    require(id>0 && Id(id)==last+1 && Id(id)<=finalId && empties==0, "unexpected addition ID");
    last=Id(id);clause.clear();hints.clear();
    for (int l; (l=input.sint())!=0;) { require(std::abs(l)<=218, "invalid p118 literal"); clause.push_back(l); }
    for (int h; (h=input.sint())!=0;) { require(h>0 && h<id, "RAT or forward references unsupported"); hints.push_back(Id(h)); }
    if (clause.empty())++empties;
    add(last,clause,hints);
  }
  require(empties==1 && last==finalId, "incomplete proof");
}

struct Block { fs::path path; size_t size; Id last; };
std::vector<Block> buildBlocks(const fs::path& source,const fs::path& temp) {
  std::vector<Block> blocks;
  Bytes raw;
  Id blockLast=originalCount;
  auto flush=[&] {
    if(raw.empty())return;
    fs::path path=temp/("block-"+std::to_string(blocks.size())+".z");
    uLongf sz=compressBound(raw.size());
    Bytes encoded(sz);
    require(compress2(encoded.data(),&sz,raw.data(),raw.size(),1)==Z_OK,"index compression failed");
    std::ofstream f(path,std::ios::binary);
    f.write(reinterpret_cast<char*>(encoded.data()),sz);
    require(f.good(),"index write failed");f.close();
    blocks.push_back({path,raw.size(),blockLast});
    raw.clear();
  };
  scan(source,[&](Id id,const Clause&,const std::vector<Id>& hs) {
    size_t prior=raw.size();
    for(Id h:hs)appendUInt(raw,h);
    uint32_t n=raw.size()-prior;
    for(int j=0;j<4;++j)raw.push_back((n>>(8*j))&255);
    blockLast=id;
    if(raw.size()>=blockTarget)flush();
  });
  flush();
  return blocks;
}

void markNeeded(const std::vector<Block>& blocks,std::vector<Id>& lastUse) {
  // A nonzero entry records that a retained later clause needs this ID.
  // The empty clause is the root; its sentinel is never used as a hint.
  lastUse[finalId]=finalId;
  for(auto it=blocks.rbegin();it!=blocks.rend();++it) {
    std::ifstream f(it->path,std::ios::binary);
    Bytes src(fs::file_size(it->path)),raw(it->size);
    f.read(reinterpret_cast<char*>(src.data()),src.size()); require(f.good(),"index read failed");
    uLongf len=raw.size();
    require(uncompress(raw.data(),&len,src.data(),src.size())==Z_OK && len==raw.size(),"index decode failed");
    size_t end=raw.size();Id id=it->last;
    while(end) {
      require(end>=4,"malformed index trailer"); end-=4;
      unsigned n=0;for(int j=0;j<4;++j)n|=unsigned(raw[end+j])<<(8*j);
      require(n<=end,"malformed index offset");
      size_t p=end-n;
      if(lastUse[id]) {
        while(p<end) {
          Id hint=readUInt(raw,p,end);
          require(hint>0 && hint<id,"malformed index edge");
          if(!lastUse[hint])lastUse[hint]=id;
        }
      }
      end-=n;--id;
    }
    fs::remove(it->path);
  }
}

using Database=std::unordered_map<Id,Clause>;
Database originals(const fs::path& cnf) {
  std::ifstream f(cnf);std::string line;
  std::getline(f,line);require(line=="p cnf 218 13374","unexpected DIMACS header");
  Database db;Id id=0;
  while(std::getline(f,line)) {
    std::istringstream row(line);Clause c;int l;
    while(row>>l && l)c.push_back(l);
    require(l==0,"truncated DIMACS"); db.emplace(++id,std::move(c));
  }
  require(id==originalCount,"missing original clause");return db;
}

struct Stats {
  uint64_t count=0,hints=0,lits=0,rawBytes=0,originalUsed=0,peakLive=0;
};
Stats emitAndReplay(const fs::path& source,const fs::path& cnf,const fs::path& output,const std::vector<Id>& lastUse) {
  auto db=originals(cnf);
  Stats stats;
  std::vector<Id> mapping(finalId+1,0);
  for(Id i=1;i<=originalCount;++i) { mapping[i]=i; if(lastUse[i])++stats.originalUsed; else db.erase(i); }
  gzFile out=gzopen(output.c_str(),"wb3");
  require(out,"cannot open compressed core");gzbuffer(out,1<<19);
  Bytes bytes;
  Id next=originalCount;
  try {
    scan(source,[&](Id id,const Clause& c,const std::vector<Id>& hs){
      if(!lastUse[id])return;
      // Strict reverse unit propagation on only the archived DIMACS clauses and earlier retained consequences.
      std::array<int8_t,219> assign{};
      for(int l:c) {
        auto& v=assign[std::abs(l)];int neg=(l>0?-1:1);
        require(v==0 || v==neg,"tautological learned clause");v=neg;
      }
      bool conflict=false;
      for(Id h:hs) {
        require(mapping[h] && db.find(h)!=db.end(),"unknown retained antecedent");
        if(conflict)continue;
        int unassigned=0,count=0;bool satisfied=false;
        for(int l:db.at(h)) {
          int v=assign[std::abs(l)];
          if(v==0){unassigned=l;++count;}
          else if((v>0)==(l>0)){satisfied=true;break;}
        }
        require(!satisfied && count<=1,"hint is neither a unit nor a conflict");
        if(!count)conflict=true;
        else assign[std::abs(unassigned)]=unassigned>0?1:-1;
      }
      require(conflict,"unterminated RUP derivation");
      mapping[id]=++next;
      bytes.clear();bytes.push_back('a');appendSInt(bytes,int(next));
      for(int l:c)appendSInt(bytes,l);
      bytes.push_back(0);
      for(Id h:hs)appendSInt(bytes,mapping[h]);
      bytes.push_back(0);
      require(gzwrite(out,bytes.data(),bytes.size())==int(bytes.size()),"core write failed");
      for(Id h:hs) if(lastUse[h]==id)db.erase(h);
      if(id!=finalId)db.emplace(id,c);
      ++stats.count;stats.hints+=hs.size();stats.lits+=c.size();stats.rawBytes+=bytes.size();
      stats.peakLive=std::max<uint64_t>(stats.peakLive,db.size());
    });
  } catch(...) {gzclose(out);throw;}
  require(gzclose(out)==Z_OK,"gzip write did not finish");
  return stats;
}

int main(int argc,char** argv) {
  try {
    require(argc==5,"usage: trim input.blrat.gz input.cnf temporary-directory output.blrat.gz");
    fs::path source=argv[1],cnf=argv[2],temp=argv[3],output=argv[4];
    require(!fs::exists(output),"refusing to overwrite an earlier core");
    require(fs::is_directory(temp)&&fs::is_empty(temp),"requires a new empty temporary directory");
    auto blocks=buildBlocks(source,temp);
    std::vector<Id> lastUse(finalId+1,0);
    markNeeded(blocks,lastUse);
    auto s=emitAndReplay(source,cnf,output,lastUse);
    std::cout<<"{\"all_retained_rup_steps_replayed\":true,\"rup_additions_including_empty\":"<<s.count<<",\"rat_additions\":0,\"original_clauses_used\":"<<s.originalUsed<<",\"retained_hints\":"<<s.hints<<",\"retained_learned_literals\":"<<s.lits<<",\"binary_bytes\":"<<s.rawBytes<<",\"gzip_level\":3,\"gzip_bytes\":"<<fs::file_size(output)<<",\"empty_id\":"<<originalCount+s.count<<",\"peak_live_retained_clauses\":"<<s.peakLive<<"}"<<std::endl;
    return 0;
  }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 2;}
}
