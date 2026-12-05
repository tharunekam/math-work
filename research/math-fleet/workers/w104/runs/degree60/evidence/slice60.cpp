// Search the base and trace-one pairs using GF(2^30) operations and small tables.
#include "model.hpp"
#include <fstream>
#include <string>

struct GoldSolver {
    std::array<U,m> images{},preimages{};
    U solve(U target) const {
        U x=0;
        while(target){
            U bit=31-__builtin_clz(target);
            if(!images[bit])return q;
            target^=images[bit]; x^=preimages[bit];
        }
        return x;
    }
    explicit GoldSolver(U frobenius) {
        for(U i=0;i<m;++i){
            U x=U(1)<<i, y=power(x,frobenius)^x;
            while(y){
                U bit=31-__builtin_clz(y);
                if(!images[bit]){images[bit]=y;preimages[bit]=x;break;}
                y^=images[bit];x^=preimages[bit];
            }
        }
    }
};
struct Slot {U value=0,index=0,epoch=0;};
struct Search {
    const Model& field;
    U s,limit,omega;
    GoldSolver gold;
    std::vector<U> coefficient;
    std::vector<Slot> seen;
    std::array<std::array<U,256>,4> half_frobenius{};
    Search(const Model& f,U base,U max_pairs): field(f),s(base),limit(max_pairs),
        omega(f.as_root(1)),gold(s==mask-1?1:s-1),coefficient(limit+1),seen(1<<19) {
        U last=0,cur=field.c;
        for(U j=1;j<=limit;++j){
            coefficient[j]=s==mask-1?cur:power(cur,mask-s);
            U fresh=mul(cur,field.c)^last;last=cur;cur=fresh;
        }
        std::array<U,30> images{};
        for(U i=0;i<m;++i)images[i]=power(U(1)<<i,U(1)<<15);
        for(U byte=0;byte<4;++byte)for(U value=0;value<256;++value){
            U result=0;
            for(U bit=0;bit<8&&8*byte+bit<m;++bit)if(value&(U(1)<<bit))result^=images[8*byte+bit];
            half_frobenius[byte][value]=result;
        }
    }
    U conjugate(U x)const{return half_frobenius[0][x&255]^half_frobenius[1][(x>>8)&255]^half_frobenius[2][(x>>16)&255]^half_frobenius[3][x>>24];}
    bool run(U r,V d,U epoch,std::ostream& out){
        U c=field.epow(field.generator,r)>>m;
        U last=0,cur=c;
        for(U j=1;j<=limit;++j){
            U b2=mul(coefficient[j],cur),next=mul(c,cur)^last;
            last=cur;cur=next;
            std::array<V,3> xs{};
            if(s==mask-1){
                // Compare outputs up to x -> x^(2^15). Conjugate input orbits are
                // disjoint once only the smaller signed circle-power index is kept.
                U partner=V(j)*(1<<15)%order;
                if(std::min(partner,order-partner)<j)continue;
                U conj=conjugate(b2),key=std::min(b2,conj);
                if(key==1){xs={0,omega&~U(1),field.lift(j)};}
                else{
                    Slot& slot=seen[((key*2654435761u)>>(32-19))];
                    if(slot.epoch!=epoch || slot.value!=key){slot={key,j|(U(b2!=key)<<31),epoch};continue;}
                    U recip=power(key,q-2);
                    if(__builtin_parity(field.trace_mask&recip))continue;
                    xs[0]=field.as_root(power(recip,q/2))&~U(1);
                    xs[1]=field.lift(slot.index&0x7fffffff);
                    if(slot.index>>31)xs[1]=field.epow(xs[1],1<<15)&~V(1);
                    xs[2]=field.lift(j);
                    if(b2!=key)xs[2]=field.epow(xs[2],1<<15)&~V(1);
                    b2=key;
                }
            }else{
                // Solve the Gold equation on squared inputs to postpone square roots.
                U squared=gold.solve(b2^1);
                if(squared==q)continue;
                U base_root=power(squared,q/2);
                xs={base_root&~U(1),(base_root^omega)&~U(1),field.lift(j)};
            }
            U b=power(b2,q/2);
            std::sort(xs.begin(),xs.end());
            require(xs[0]<xs[1]&&xs[1]<xs[2],"repeat among six inputs");
            for(V x:xs)require((field.epow(x,d)^field.epow(x^1,d))==b,"raw power mismatch");
            out<<s<<','<<r<<','<<d<<",6,"<<b<<','<<xs[0]<<','<<xs[1]<<','<<xs[2]<<','<<j<<'\n';
            return true;
        }
        out<<s<<','<<r<<','<<d<<",open,,,,,"<<limit<<'\n';
        return false;
    }
};
int main(int argc,char**argv){
    require(argc==7,"usage: slice60 inventory base shard shard_count limit output");
    U base=std::stoul(argv[2]),shard=std::stoul(argv[3]),shards=std::stoul(argv[4]);
    Model f;Search search(f,base,std::stoul(argv[5]));
    std::ifstream rows(argv[1]);std::ofstream out(argv[6]);
    out<<"s,r,d,status,output,x0,x1,x2,pairs_tested\n";
    unsigned count=0,closed=0,index=0;
    U s,r;V d;
    while(rows>>s>>r>>d){
        if(s!=base || index++%shards!=shard)continue;
        require(d%mask==s&&d%order==r,"bad CRT");
        ++count;closed+=search.run(r,d,count,out);
        if(count%8192==0){out.flush();std::cerr<<"examined="<<count<<" open="<<count-closed<<'\n';}
    }
    std::cerr<<"s="<<s<<" tested_base="<<base<<" examined="<<count<<" six="<<closed<<" eta="<<f.eta<<" generator="<<f.generator<<'\n';
}
