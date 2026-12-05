#include "tower.hpp"
// A bounded-memory table can discard candidates after a hash conflict.
// Only an explicit six-input direct replay is a negative certificate.
struct Slot {
    V key_and_epoch = 0;
    U first = 0, second = 0;
};
struct Inputs {
    const Tower &field;
    std::vector<U> b_rep;
    V domain, permutation_mask;
    explicit Inputs(const Tower &f):field(f) {
        // Full-degree imaginary parts make the chosen inputs disjoint modulo
        // Frobenius, conjugation and the translation x -> x+1.
        for(U b=2;b<f.q;++b)
            if(!f.canon_shift[b] && f.orbit_length[b]==f.m) b_rep.push_back(b);
        check(!b_rep.empty(),"no full-degree imaginary inputs");
        domain=V(b_rep.size())*(f.q/4);
        permutation_mask=1;
        while(permutation_mask<domain)permutation_mask<<=1;
        --permutation_mask;
    }
    V input(U i) const {
        V z=(V(i)*0x82a2b175229d6a5bULL)&permutation_mask;
        z^=z>>12; z=(z*0x9e3779b97f4a7c15ULL)&permutation_mask; z^=z>>11;
        if(z>=domain)return 0;
        U b=b_rep[z/(field.q/4)], free=(z%(field.q/4))<<1;
        U pivot=U(1)<<(31-__builtin_clz(b)), lo=free&(pivot-1);
        return field.pack(lo|((free-lo)<<1),b);
    }
};
int main(int argc,char**argv) {
    check(argc==7,"usage: lowmem m low inventory slot_bits sample_max start_index");
    Tower f(std::stoul(argv[1]),std::stoul(argv[2],nullptr,0));
    Inputs sample(f);
    U slot_bits=std::stoul(argv[4]), limit=std::stoul(argv[5]), start=std::stoul(argv[6]);
    check(slot_bits<28 && limit<0x7fffffffu, "unsupported limits");
    std::vector<Slot> slots(U(1)<<slot_bits);
    std::vector<V> dir(f.q);
    std::vector<U> basepow(f.q);
    std::ifstream in(argv[3]); U s,r,si,ri,epoch=0,idx=0; V d;
    std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n";
    while(in>>s>>r>>d>>si>>ri) {
        if(s>si || (s==si&&r>ri))continue;
        if(idx++<start)continue;
        ++epoch; bool rejected=false;
        for(U x=1;x<f.q;++x)basepow[x]=f.exp[V(f.log[x])*s%f.mask];
        for(U v=0;v<f.q;++v) {
            V z=f.circle[V(f.genidx[v])*r%f.h]; U c=basepow[f.scale[v]];
            dir[v]=f.pack(f.mul(c,U(z)&f.mask),f.mul(c,U(z>>f.m)));
        }
        U examined=0;
        for(V cursor=1;examined<limit && cursor<=sample.permutation_mask && cursor<=UINT32_MAX;++cursor) {
            U i=U(cursor);
            V x=sample.input(i);
            if(!x)continue;
            ++examined;
            U a=x&f.mask,b=x>>f.m,c=basepow[b];
            V y=dir[f.div(a,b)]^dir[f.div(a^1,b)];
            V k=f.key(f.pack(f.mul(c,U(y)&f.mask),f.mul(c,U(y>>f.m))));
            V z=k; z^=z>>23; z*=0x9e3779b97f4a7c15ULL; z^=z>>32;
            Slot &t=slots[U(z)&(slots.size()-1)];
            V tag=(V(epoch)<<48)|k;
            if((t.key_and_epoch>>48)!=epoch) {
                t.key_and_epoch=tag; t.first=i; t.second=0;
            } else if(t.key_and_epoch==tag) {
                if(!t.second) {t.second=i; continue;}
                std::vector<V> ws;
                for(U j:{t.first,t.second,i}){
                    V u=f.align(sample.input(j),d,k);
                    check((f.power(u,d)^f.power(u^1,d))==k,"raw witness replay failed");
                    ws.push_back(u);
                }
                std::sort(ws.begin(),ws.end());
                check(ws[0]<ws[1]&&ws[1]<ws[2],"repeated pair");
                std::cout<<s<<','<<r<<','<<d<<",6,"<<k<<','<<ws[0]<<','<<ws[1]<<','<<ws[2]<<','<<examined<<std::endl;
                rejected=true;break;
            }
        }
        if(!rejected)std::cout<<s<<','<<r<<','<<d<<",unresolved,,,,,"<<examined<<std::endl;
    }
}
