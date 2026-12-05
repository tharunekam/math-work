// Generate direct six-input obstructions on the base and relative-trace-one slices.
#include "model.hpp"
#include <fstream>
#include <string>

struct GoldSolver {
    std::array<U, m> image{}, preimage{};
    explicit GoldSolver(U frobenius) {
        for (U i = 0; i < m; ++i) {
            U x = U(1) << i, y = power(x, frobenius) ^ x;
            while (y) {
                U bit = 31 - __builtin_clz(y);
                if (!image[bit]) {
                    image[bit] = y;
                    preimage[bit] = x;
                    break;
                }
                y ^= image[bit];
                x ^= preimage[bit];
            }
        }
    }
    U solve(U y) const {
        U x = 0;
        while (y) {
            U bit = 31 - __builtin_clz(y);
            if (!image[bit]) return q;
            y ^= image[bit];
            x ^= preimage[bit];
        }
        return x;
    }
};

struct Slot { U value=0, index=0, epoch=0; };

struct Search {
    const Model& field;
    U s, limit, omega;
    GoldSolver gold;
    std::vector<U> coefficient;
    std::vector<Slot> seen;
    std::array<std::array<U,256>,4> conjugation{};

    Search(const Model& f, U base, U n)
        : field(f), s(base), limit(n), omega(f.as_root(1)),
          gold(s == mask-1 ? 1 : s-1), coefficient(n+1), seen(1<<19) {
        U last=0, cur=field.c;
        for (U j=1; j<=n; ++j) {
            coefficient[j] = s == mask-1 ? cur : power(cur, mask-s);
            U next = mul(cur, field.c) ^ last;
            last=cur; cur=next;
        }
        std::array<U,m> images{};
        for (U i=0; i<m; ++i) images[i]=power(U(1)<<i,1<<15);
        for (U byte=0; byte<4; ++byte) for (U v=0; v<256; ++v) {
            U y=0;
            for (U bit=0; bit<8 && 8*byte+bit<m; ++bit)
                if (v & (1u<<bit)) y^=images[8*byte+bit];
            conjugation[byte][v]=y;
        }
    }
    U conjugate(U x) const {
        return conjugation[0][x&255] ^ conjugation[1][(x>>8)&255]
             ^ conjugation[2][(x>>16)&255] ^ conjugation[3][x>>24];
    }
    bool run(U r, V d, U epoch, std::ostream& out) {
        U c = field.epow(field.generator,r)>>m;
        U last=0, cur=c;
        for (U j=1; j<=limit; ++j) {
            U b2=mul(coefficient[j],cur), next=mul(c,cur)^last;
            last=cur; cur=next;
            std::array<V,3> xs{};
            if (s==mask-1) {
                U partner=V(j)*(1<<15)%order;
                if (std::min(partner,order-partner)<j) continue;
                U key=std::min(b2,conjugate(b2));
                if (key==1) xs={0,omega&~U(1),field.lift(j)};
                else {
                    Slot& slot=seen[(key*2654435761u)>>(32-19)];
                    if (slot.epoch!=epoch || slot.value!=key) {
                        slot={key,j|(U(b2!=key)<<31),epoch};
                        continue;
                    }
                    U recip=power(key,q-2);
                    if (__builtin_parity(field.trace_mask&recip)) continue;
                    xs[0]=field.as_root(power(recip,q/2))&~U(1);
                    xs[1]=field.lift(slot.index&0x7fffffff);
                    if (slot.index>>31) xs[1]=field.epow(xs[1],1<<15)&~V(1);
                    xs[2]=field.lift(j);
                    if (b2!=key) xs[2]=field.epow(xs[2],1<<15)&~V(1);
                    b2=key;
                }
            } else {
                U squared=gold.solve(b2^1);
                if (squared==q) continue;
                U root=power(squared,q/2);
                xs={root&~U(1),(root^omega)&~U(1),field.lift(j)};
            }
            U b=power(b2,q/2);
            std::sort(xs.begin(),xs.end());
            require(xs[0]<xs[1] && xs[1]<xs[2],"repeated input pair");
            for (V x:xs) require((field.epow(x,d)^field.epow(x^1,d))==b,"direct replay failed");
            out<<s<<','<<r<<','<<d<<",6,"<<b<<','<<xs[0]<<','<<xs[1]<<','<<xs[2]<<','<<j<<'\n';
            return true;
        }
        out<<s<<','<<r<<','<<d<<",open,,,,,"<<limit<<'\n';
        return false;
    }
};

int main(int argc, char** argv) {
    require(argc==7,"usage: slice60 inventory base shard shard_count limit output");
    U base=std::stoul(argv[2]), shard=std::stoul(argv[3]), shards=std::stoul(argv[4]);
    Model field;
    Search search(field,base,std::stoul(argv[5]));
    std::ifstream rows(argv[1]); std::ofstream out(argv[6]);
    require(bool(rows)&&bool(out),"could not open inventory or output");
    out<<"s,r,d,status,output,x0,x1,x2,pairs_tested\n";
    U n=0,closed=0,index=0,s,r; V d;
    while (rows>>s>>r>>d) {
        if (s!=base || index++%shards!=shard) continue;
        require(d%mask==s && d%order==r,"bad CRT");
        ++n; closed+=search.run(r,d,n,out);
    }
    std::cout<<"base="<<base<<" examined="<<n<<" six="<<closed<<" eta="<<field.eta
             <<" generator="<<field.generator<<'\n';
}
