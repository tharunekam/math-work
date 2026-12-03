#include <zlib.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
struct Reader {
  gzFile f;
  unsigned char buffer[1 << 18];
  int used=0, at=0;
  uint64_t count=0;
  Reader(const char* p) {f=gzopen(p,"rb"); if(!f) throw std::runtime_error("gzip open failed"); gzbuffer(f, 1 << 19);}
  ~Reader(){gzclose(f);}
  int read(){
    if(at==used){ used=gzread(f,buffer,sizeof(buffer)); at=0; if(used<0) throw std::runtime_error("gzip decode error"); if(!used)return -1; }
    ++count;return buffer[at++];
  }
  int64_t sint(){
    uint64_t n=0;
    for(int shift=0;shift<57;shift+=7){
      int v=read();if(v<0)throw std::runtime_error("incomplete final integer");
      n|=static_cast<uint64_t>(v&127)<<shift;
      if(v<128) return (n&1) ? -static_cast<int64_t>(n>>1) : static_cast<int64_t>(n>>1);
    }
    throw std::runtime_error("too-long integer");
  }
};
int main(int argc,char** argv){
 if(argc!=2)return 2; Reader r(argv[1]);uint64_t rup=0,rat=0,hints=0,dels=0,delids=0,lits=0,empty=0,last=13374,lastComplete=0;
 bool normal=false;std::string reason="";try {
  for(;;){
   int op=r.read();
   if(op<0){normal=true;break;}
   if(op=='d'){uint64_t ds=0;while(int64_t n=r.sint()){if(n<0)throw std::runtime_error("negative deletion id");++ds;}++dels;delids+=ds;}
   else if(op=='a'){
    int64_t ident=r.sint();if(ident<=static_cast<int64_t>(last))throw std::runtime_error("nonascending addition id");uint64_t ls=0,hs=0;bool hasRat=false;
    while(int64_t n=r.sint()){if(n < -218 || n > 218)throw std::runtime_error("literal exceeds board range");++ls;}
    while(int64_t n=r.sint()){if(n<0)hasRat=true; if(std::abs(n)>=ident)throw std::runtime_error("nonbackwards hint");++hs;}
    if(hasRat)++rat;else ++rup;
    if(ls==0)++empty;
    last=ident;lits+=ls;hints+=hs;
   }else throw std::runtime_error("unknown record");
   lastComplete=r.count;
  }
 }catch(std::exception& e){reason=e.what();}
 std::cout<<"{\"full_binary_stream_well_framed\":"<<(normal?"true":"false")<<",\"framing_failure\":\""<<reason<<"\",\"read_binary_bytes\":"<<r.count<<",\"last_complete_offset\":"<<lastComplete<<",\"rup_additions_including_empty\":"<<rup<<",\"rat_additions\":"<<rat<<",\"learned_literal_count\":"<<lits<<",\"hints_including_rat_markers\":"<<hints<<",\"delete_actions\":"<<dels<<",\"deleted_ids\":"<<delids<<",\"empty_additions\":"<<empty<<",\"last_fully_parsed_clause_id\":"<<last<<",\"derivations_replayed\":false}"<<std::endl;
}
