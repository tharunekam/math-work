// Native GMP model of w=1 redPass, bluePass, propagate and RankPicker. All
// shifts are constant-distance natural-number shifts as in PropagationSound.
#include <gmpxx.h>
#include <array>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using N=mpz_class;
using P=std::pair<N,N>;
using Clock=std::chrono::steady_clock;

struct Geometry {
    std::array<N,109> rv;
    std::array<N,16> bv;
    const N cover=(N(1)<<218)-1;
    std::vector<N> masks;
    std::vector<unsigned char> data;
    std::size_t pos=0,limit=0;
    std::uint64_t nodes=0,branches=0,leaves=0,sweeps=0,scans=0,countSteps=0;
    unsigned maxSweeps=0;
    Geometry(const char* cnf, const char* stream, std::size_t limit):limit(limit) {
        for(int d=1;d<=108;++d)rv[d]=(N(1)<<(218-2*d))-1;
        for(int d=1;d<=15;++d)bv[d]=(N(1)<<(218-14*d))-1;
        std::ifstream in(cnf);std::string line;
        while(std::getline(in,line)){
            if(line.empty()||line[0]=='c'||line[0]=='p')continue;
            std::istringstream row(line);N m=0;int l,count=0;bool positive=true;
            while(row>>l&&l) {positive&=(l>0);++count;if(l>0)mpz_setbit(m.get_mpz_t(),l-1);}
            if(positive&&count>1)masks.push_back(m);
        }
        if(masks.size()!=1575)throw std::runtime_error("positive clauses");
        std::ifstream bytes(stream,std::ios::binary);
        data.assign(std::istreambuf_iterator<char>(bytes),std::istreambuf_iterator<char>());
    }
    static P join(const P& left,const P& right,int shift) {
        N all=right.first>>shift;
        return {left.first&all,(left.second&all)|(left.first&(right.second>>shift))};
    }
    bool propagate(N& r,N& b){
        for(unsigned t=1;t<=218;++t){
            ++sweeps; maxSweeps=std::max(maxSweeps,t);
            N bn=b;
            for(int d=108;d>=1;--d){
                N next=r>>d,end=next>>d;
                bn|=(next&end&rv[d])|((r&end&rv[d])<<d)|((r&next&rv[d])<<(2*d));
            }
            N bad=r&bn,extra=0;
            P base{bn,cover};
            for(int d=15;d>=1;--d){
                P pair=join(base,base,d), four=join(pair,pair,2*d), eight=join(four,four,4*d);
                P twelve=join(eight,four,8*d),fourteen=join(twelve,pair,12*d),fifteen=join(fourteen,base,14*d);
                bad|=fifteen.first&bv[d];
                N x=fifteen.second&bv[d];
                x|=x<<d;x|=x<<(2*d);x|=x<<(4*d);x|=x<<(7*d);
                extra|=x^(x&bn);
            }
            N rn=r|extra;
            if((bad|(rn&bn))!=0)return false;
            if(rn==r&&bn==b)return true;
            r.swap(rn);b.swap(bn);
        }
        return true;
    }
    int readBit(){if(pos>=831407)throw std::runtime_error("unexpected EOF");int x=(data[pos/8]>>(7-pos%8))&1;++pos;return x;}
    int choose(const N&r,const N&b) {
        int best=16;N saved;
        for(const N& m:masks){
            ++scans;
            if((r&m)!=0)continue;
            N free=m^(m&b),bits=free;
            int count=0;
            while(count<best&&bits!=0){bits&=bits-1;++count;++countSteps;}
            if(count<best){best=count;saved=free;if(count<=2)break;}
        }
        if(best<2||best>15)throw std::runtime_error("sweep/UP mismatch");
        int width=std::bit_width(unsigned(best-1)), cut=(1<<width)-best;
        int x=0;for(int k=1;k<width;++k)x=2*x+readBit();
        int rank=x<cut?x:2*x+readBit()-cut;
        for(int i=0;i<rank;++i)saved&=saved-1;
        return mpz_scan1(saved.get_mpz_t(),0);
    }
    bool visit(N r,N b,unsigned depth) {
        if(nodes>=limit)return false;
        ++nodes;
        if(!depth)throw std::runtime_error("depth");
        if(!propagate(r,b)){++leaves;return true;}
        ++branches;
        int site=choose(r,b);
        return visit(r|(N(1)<<site),b,depth-1)&&visit(r,b|(N(1)<<site),depth-1);
    }
};
int main(int argc,char** argv){
    if(argc!=7)return 2;
    Geometry g(argv[1],argv[2],std::stoull(argv[3]));
    g.pos=std::stoull(argv[6]); auto start=Clock::now();
    bool done=g.visit(N(argv[4],0),N(argv[5],0),48);
    double seconds=std::chrono::duration<double>(Clock::now()-start).count();
    std::cout<<"{\"complete\":"<<(done?"true":"false")<<",\"nodes\":"<<g.nodes<<",\"branches\":"<<g.branches
             <<",\"UP_leaves\":"<<g.leaves<<",\"rank_bit_end\":"<<g.pos<<",\"sweeps\":"<<g.sweeps
             <<",\"max_sweeps_at_node\":"<<g.maxSweeps<<",\"mask_scans\":"<<g.scans<<",\"clear_lowest_ops\":"
             <<g.countSteps<<",\"seconds\":"<<seconds<<"}\n";
}
