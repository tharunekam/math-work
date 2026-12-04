// Independent generic watched-clause UP and preorder split-tree replay.
// The child search used specialized binary/ternary masks; replay reads all
// original clauses directly and does not use its code or scanned conflicts.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word=std::uint64_t;
using Mask=std::array<Word,4>;

struct BitWriter {
    std::ofstream file;
    int partial=0, filled=0;
    std::uint64_t bits=0;
    explicit BitWriter(const char* path):file(path,std::ios::binary){}
    void write(int value,int width) {
        for(int i=width-1;i>=0;--i) {
            partial=(partial<<1)|((value>>i)&1);++filled;++bits;
            if(filled==8) {file.put(static_cast<char>(partial));partial=0;filled=0;}
        }
    }
    void finish() {if(filled)file.put(static_cast<char>(partial<<(8-filled)));file.close();}
};

struct Replay {
    std::vector<std::vector<int>> clauses, watchers;
    std::vector<int> val,trail;
    std::size_t head=0;
    int n=0,m=0;
    std::ifstream hints;
    std::vector<Mask> pos;
    Mask red{},blue{};
    std::array<std::uint64_t,17> sizes{};
    std::uint64_t branches=0, leaves=0;
    int depthMax=0;
    BitWriter ranked;
    std::ofstream samples;
    std::array<bool,5> sampled{};
    static std::string hex(const Mask& m) {
        std::ostringstream out;out<<"0x"<<std::hex<<std::setfill('0');
        for(int j=3;j>=0;--j)out<<std::setw(16)<<m[j];
        return out.str();
    }
    int sign(int l) const {return val[std::abs(l)]*(l>0?1:-1);}
    int idx(int l) const {return 2*std::abs(l)+(l<0);}
    bool set(int l) {
        if(sign(l))return sign(l)>0;
        int v=std::abs(l)-1;
        val[v+1]=l>0?1:-1;
        (l>0?red:blue)[v/64]|=Word(1)<<(v%64);
        trail.push_back(l);return true;
    }
    void undo(std::size_t h) {
        while(trail.size()>h){
            int l=trail.back();trail.pop_back();
            int v=std::abs(l)-1; val[v+1]=0;
            (l>0?red:blue)[v/64]&=~(Word(1)<<(v%64));
        }
        head=h;
    }
    bool propagate() {
        while(head<trail.size()){
            int bad=-trail[head++];
            auto& list=watchers[idx(bad)];
            for(std::size_t i=0;i<list.size();){
                int num=list[i];auto& row=clauses[num];
                if(row[1]==bad)std::swap(row[0],row[1]);
                if(row[0]!=bad)throw std::runtime_error("stale watch");
                if(sign(row[1])>0){++i;continue;}
                auto it=std::find_if(row.begin()+2,row.end(),[&](int l){return sign(l)>=0;});
                if(it!=row.end()){
                    std::swap(row[0],*it);
                    watchers[idx(row[0])].push_back(num);
                    list[i]=list.back();list.pop_back();
                }else{
                    if(!set(row[1]))return false;
                    ++i;
                }
            }
        }
        return true;
    }
    Replay(const char* cnf,const char* src,const char* out,const char* pilots):hints(src,std::ios::binary),ranked(out),samples(pilots){
        std::ifstream input(cnf);std::string line;std::vector<int> units;
        while(std::getline(input,line)){
            if(line.empty()||line[0]=='c')continue;
            std::istringstream s(line);
            if(line[0]=='p'){
                std::string p,k;s>>p>>k>>n>>m;
                if(p!="p"||k!="cnf"||n<1||n>255)throw std::runtime_error("header");
                watchers.resize(2*n+2); val.resize(n+1);continue;
            }
            std::vector<int> row; int l=0;
            while(s>>l&&l){if(std::abs(l)>n)throw std::runtime_error("literal");row.push_back(l);}
            if(l||row.empty())throw std::runtime_error("clause");
            int id=clauses.size();clauses.push_back(row);
            if(row.size()==1){units.push_back(row[0]);continue;}
            for(int j=0;j<2;++j)watchers[idx(row[j])].push_back(id);
            if(std::all_of(row.begin(),row.end(),[](int x){return x>0;})){
                Mask mask{};for(int v:row){--v;mask[v/64]|=Word(1)<<(v%64);}pos.push_back(mask);
            }
        }
        if((int)clauses.size()!=m)throw std::runtime_error("count");
        for(int l:units)if(!set(l))throw std::runtime_error("contradictory input units");
    }
    void rank(int split) {
        int best=17;Mask candidates{};
        for(const auto& mask:pos){
            if((red[0]&mask[0])||(red[1]&mask[1])||(red[2]&mask[2])||(red[3]&mask[3]))continue;
            Mask open{};int size=0;
            for(int i=0;i<4;++i){open[i]=mask[i]&~blue[i];size+=std::popcount(open[i]);}
            if(size<best){best=size;candidates=open;if(size==2)break;}
        }
        int var=split-1;
        if(best<2||best>16||!(candidates[var/64]&(Word(1)<<(var%64))))
            throw std::runtime_error("split outside first shortest live positive clause");
        int rank=0;
        for(int j=0;j<var/64;++j)rank+=std::popcount(candidates[j]);
        rank+=std::popcount(candidates[var/64]&((Word(1)<<(var%64))-1));
        ++sizes[best];
        int b=std::bit_width(static_cast<unsigned>(best-1)), cutoff=(1<<b)-best;
        if(rank<cutoff)ranked.write(rank,b-1);
        else ranked.write(rank+cutoff,b);
    }
    void visit(int d){
        depthMax=std::max(depthMax,d);
        auto startBits=ranked.bits, beforeBranches=branches;
        auto startRed=red,startBlue=blue;
        if(!propagate()){++leaves;return;}
        int l=hints.get();
        if(l==std::char_traits<char>::eof()||l<1||l>n||val[l])
            throw std::runtime_error("invalid or exhausted branch hint");
        rank(l);
        ++branches;
        auto before=trail.size();
        set(l);visit(d+1);undo(before);
        set(-l);visit(d+1);undo(before);
        auto size=branches-beforeBranches;
        int kind=size>=255 && size<=350?4:size>=40&&size<=64?3:size>=12&&size<=16?2:size>=3&&size<=5?1:size==1?0:-1;
        if(kind>=0&&!sampled[kind]) {
            sampled[kind]=true;
            startRed[3]|=Word(1)<<(217-192);
            samples<<"{\"branches\":"<<size<<",\"begin\":"<<startBits<<",\"end\":"<<ranked.bits
                   <<",\"red\":\""<<hex(startRed)<<"\",\"blue\":\""<<hex(startBlue)<<"\"}\n";
        }
    }
    void run(){
        auto start=std::chrono::steady_clock::now();
        visit(0);
        if(hints.peek()!=std::char_traits<char>::eof())throw std::runtime_error("unused hints");
        ranked.finish();
        auto s=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout<<"{\"complete\":true,\"branches\":"<<branches<<",\"up_conflict_leaves\":"<<leaves
             <<",\"peak_depth\":"<<depthMax<<",\"rank_bits\":"<<ranked.bits<<",\"seconds\":"<<s
             <<",\"shortest_clause_sizes\":{";
        bool first=true;
        for(int j=2;j<=16;++j)if(sizes[j]){
            if(!first)std::cout<<",";
            first=false;std::cout<<"\""<<j<<"\":"<<sizes[j];
        }
        std::cout<<"}}\n";
    }
};
int main(int argc,char** argv){if(argc!=5)return 2;Replay(argv[1],argv[2],argv[3],argv[4]).run();}
