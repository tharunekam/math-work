#include "tower.hpp"
struct Sample { U b, v, w; };
struct Slots {
    std::vector<V> key;
    std::vector<U> stamp, first, second;
    U mask;
    explicit Slots(U n):key(n),stamp(n),first(n),second(n),mask(n-1){}
    U index(V y, U epoch) const {
        V z=y; z^=z>>23; z*=0x9e3779b97f4a7c15ULL; z^=z>>32;
        U i=U(z)&mask;
        while(stamp[i]==epoch && key[i]!=y) i=(i+1)&mask;
        return i;
    }
};
int main(int argc,char**argv) {
    check(argc==6,"usage: full_collision base_degree polynomial_low candidates.tsv sample_size first_index");
    U m=std::stoul(argv[1]), size=std::stoul(argv[4]), start=std::stoul(argv[5]);
    Tower F(m,std::stoul(argv[2],nullptr,0));
    U q=F.q, a=q-1, h=q+1;
    std::vector<U> bs;
    for (U b = 2; b < q; ++b) {
        if (F.canon_shift[b]) continue;
        U orbit = 1, conjugate = F.mul(b, b);
        while (conjugate != b) {
            conjugate = F.mul(conjugate, conjugate);
            ++orbit;
        }
        if (orbit == m) bs.push_back(b);
    }
    V domain=V(bs.size())*(q/4);
    V perm_mask=1;
    while(perm_mask<domain) perm_mask<<=1;
    --perm_mask;
    std::vector<Sample> inputs;
    inputs.reserve(size);
    for(V i=0;i<=perm_mask && inputs.size()<size;++i) {
        V z=(i*0x82a2b175229d6a5bULL)&perm_mask;
        z^=z>>12; z=(z*0x9e3779b97f4a7c15ULL)&perm_mask; z^=z>>11;
        if(z>=domain)continue;
        U b=bs[z/(q/4)], free=(z%(q/4))<<1;
        U pivot=U(1)<<(31-__builtin_clz(b)), lo=free&(pivot-1);
        U x=lo|((free-lo)<<1);
        inputs.push_back({b,F.div(x,b),F.div(x^1,b)});
    }
    check(inputs.size()==size,"sample too large");
    U table=1; while(table<2*size) table<<=1;
    Slots slots(table);
    std::ifstream infile(argv[3]);
    std::vector<U> basepow(q);
    std::vector<V> dir(q);
    U s,r,si,ri,idx=0,epoch=0;
    V d;
    std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n";
    while(infile>>s>>r>>d>>si>>ri) {
        if(s>si || (s==si&&r>ri))continue;
        if(idx++<start)continue;
        ++epoch;
        for(U x=1;x<q;++x) basepow[x]=F.exp[(V(F.log[x])*s)%a];
        for(U v=0;v<q;++v) {
            V z=F.circle[(V(F.genidx[v])*r)%h];
            U c=basepow[F.scale[v]];
            dir[v]=F.pack(F.mul(c,U(z)&a),F.mul(c,U(z>>m)));
        }
        bool rejected=false;
        for(U i=0;i<size;++i) {
            const auto &u=inputs[i];
            V y=dir[u.v]^dir[u.w];
            U c=basepow[u.b];
            V k=F.key(F.pack(F.mul(c,U(y)&a),F.mul(c,U(y>>m))));
            U j=slots.index(k,epoch);
            if(slots.stamp[j]!=epoch) {
                slots.stamp[j]=epoch; slots.key[j]=k; slots.first[j]=i; slots.second[j]=size;
            } else if(slots.second[j]==size) slots.second[j]=i;
            else {
                std::vector<V> witness;
                for(U hit:{slots.first[j],slots.second[j],i}) {
                    auto v=inputs[hit];
                    V x=F.align(F.pack(F.mul(v.v,v.b),v.b),d,k);
                    check((F.power(x,d)^F.power(x^1,d))==k,"replay mismatch");
                    witness.push_back(x);
                }
                std::sort(witness.begin(),witness.end());
                check(witness[0]<witness[1]&&witness[1]<witness[2],"inputs repeated");
                std::cout<<s<<','<<r<<','<<d<<",6,"<<k<<','<<witness[0]<<','<<witness[1]<<','<<witness[2]<<','<<i+1<<std::endl;
                rejected=true;break;
            }
        }
        if(!rejected) std::cout<<s<<','<<r<<','<<d<<",unresolved,,,,,"<<size<<std::endl;
    }
}
