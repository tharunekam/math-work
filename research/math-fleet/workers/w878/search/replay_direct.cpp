// Standalone reader for the unconditional ClassifierSym transcript. This code
// neither chooses branch order nor reuses any generation-side bounds.
#include <zlib.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

using Wide=unsigned __int128;
using Word=uint64_t;
constexpr Wide one(int i){return Wide(1)<<i;}
bool active(int i){return i>=0 && i<35 && (i<16 || i>=31);}
int take(Wide& s){
    uint64_t lo=s;int i=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(s>>64));s&=s-1;return i;
}
struct Input{
    gzFile handle;std::array<unsigned char,65536> buf;int at=0,end=0;
    explicit Input(const char*p):handle(gzopen(p,"rb")){if(!handle)throw std::runtime_error("input open");}
    ~Input(){gzclose(handle);}
    int byte(){
        if(at==end){end=gzread(handle,buf.data(),buf.size());at=0;if(end<=0)return -1;}
        return buf[at++];
    }
    int token(){int a=byte(),b=byte();if(a<0||b<0)throw std::runtime_error("incomplete transcript");return a+256*b;}
};
struct Replay {
    std::array<Wide,70> adj{},no{};
    std::array<int,70> deg{};
    uint64_t nodes=0,dead=0,sym=0,models=0;int depth=0;
    Input in;std::ifstream pos;
    Replay(const char*t,const char*m):in(t),pos(m){if(!pos)throw std::runtime_error("model open");}
    void edge(int p,int l,bool add,bool positive){
        int c=l+35;auto &a=positive?adj:no;
        if(bool(a[p]&one(c))==add)throw std::runtime_error("incorrect edge toggle");
        a[p]^=one(c);a[c]^=one(p);
        if(positive){deg[p]+=add?1:-1;deg[c]+=add?1:-1;}
    }
    void init(int mask){
        auto e=[&](int p,int l){edge(p,l,true,true);};
        e(20,26);
        for(int i=0;i<2;i++){e(20,24+i);e(21+i,26);}
        for(int i=0;i<4;i++){e(16+i,24+i/2);e(21+i/2,27+i);}
        for(int i=0;i<8;i++){e(16+i/2,16+i);e(23+i,27+i/2);}
        for(int i=0;i<16;i++){e(i,16+i/2);e(23+i/2,i);}
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)edge(31+i,31+j,true,mask>>((4*i)+j)&1);
    }
    Wide ball(int v)const{
        Wide reached=one(v),fr=reached;
        for(int d=0;d<7 && fr;d++){
            Wide ns=0;while(fr)ns|=adj[take(fr)];
            fr=ns&~reached;reached|=fr;
        }
        return reached;
    }
    bool deficient(int v)const{
        if(!active(v%35))return false;
        Wide bad=ball(v)|no[v];
        int ex=0;bool first=false,second=false;
        for(int w=0;w<35;w++)if(active(w)){
            int opp=w+(v<35?35:0);
            if(deg[opp]>=3 || (bad&one(opp)))continue;
            if(w<8)first=true;else if(w<16)second=true;else ex++;
        }
        return deg[v]+int(first)+int(second)+std::min(3,ex)<3;
    }
    void visit(int level){
        nodes++;depth=std::max(depth,level);int t=in.token();
        if(t<70){if(!deficient(t))throw std::runtime_error("false dead claim");dead++;return;}
        if(t==65535){
            for(int i=0;i<35;i++){
                Word row;if(!(pos>>row)||Wide(row)!=(adj[i]>>35))throw std::runtime_error("incorrect model rows");
                if(deg[i]!=3||deg[i+35]!=3)throw std::runtime_error("model not cubic");
            }
            models++;return;
        }
        int code=t-70,l=code%35,p=(code/35)%35,k=code/1225;
        if(!active(p)||!active(l)||k>8)throw std::runtime_error("invalid split");
        int lower=0,end=1;
        if(k){
            sym++;int j=k<=4?l:p;int size=1<<((k-1)%4+1);
            if(j>=16)throw std::runtime_error("nonleaf symmetry");
            lower=j/size*size;end=lower+size;
            int base=(k<=4?35:0);
            for(int u=lower;u<end;u++){
                int v=base+u;
                int treeParent=k<=4?23+u/2:35+16+u/2;
                if(adj[v]!=one(treeParent)||no[v]!=no[j+base])throw std::runtime_error("false symmetry");
            }
        }
        edge(p,l,true,true);visit(level+1);edge(p,l,false,true);
        auto exclusion=[&](bool add){for(int u=lower;u<end;u++)edge(k>4?u:p,k&&k<=4?u:l,add,false);};
        exclusion(true);visit(level+1);exclusion(false);
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 1;
    try {
        int m=std::stoi(argv[1]);Replay v(argv[2],argv[3]);v.init(m);v.visit(0);
        if(v.in.byte()!=-1)throw std::runtime_error("trailing decision data");
        Word extra;if(v.pos>>extra)throw std::runtime_error("trailing model");
        std::cout<<"{\"mask\":"<<m<<",\"nodes\":"<<v.nodes<<",\"dead\":"<<v.dead<<",\"models\":"<<v.models
                 <<",\"sym_splits\":"<<v.sym<<",\"depth\":"<<v.depth<<",\"verified\":true}\n";
    } catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}
}
