// Generate and replay fifth-site certificates using finite-field scalar recurrences.
// Compile with: c++ -O3 -std=c++17 verify_fifth_phases.cpp -o verify_fifth_phases
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint32_t;
using W = std::uint64_t;
using Pair = std::pair<U,U>;

static void require(bool ok, const char *reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Field {
    U p, k, q, high, modulus = 0;
    std::vector<U> logs, powers;

    Field(U p_, U k_, U q_) : p(p_), k(k_), q(q_), high(q_/p_) {}

    U add(U a, U b) const {
        if (p == 2) return a ^ b;
        if (k == 1) return a+b < p ? a+b : a+b-p;
        U v=0, place=1;
        while (a || b) {
            U c=a%p+b%p;
            v += (c<p?c:c-p)*place;
            place*=p; a/=p; b/=p;
        }
        return v;
    }

    U sub(U a, U b) const {
        if (p == 2) return a ^ b;
        if (k == 1) return a>=b ? a-b : a+p-b;
        U v=0, place=1;
        while (a || b) {
            U c=a%p, d=b%p;
            v += (c>=d?c-d:c+p-d)*place;
            place*=p; a/=p; b/=p;
        }
        return v;
    }

    U scale(U a, U c) const {
        if (c == 0) return 0;
        if (c == 1) return a;
        U v=0, place=1;
        while (a) {
            v += (a%p*c%p)*place;
            place*=p; a/=p;
        }
        return v;
    }

    bool install(U h) {
        if (k == 1) return h == 0;
        if (h >= q || h%p == 0) return false;
        modulus=h;
        std::vector<U> scaled(p);
        for (U i=0;i<p;++i) scaled[i]=scale(h,i);
        logs.assign(q,q); powers.resize(2*(q-1));
        U v=1;
        for (U j=0;j<q-1;++j) {
            if (!v || logs[v] != q) return false;
            logs[v]=j; powers[j]=powers[j+q-1]=v;
            v=add((v%high)*p,scaled[v/high]);
        }
        return v==1;
    }

    U mul(U a, U b) const {
        if (k == 1) return U(W(a)*b%p);
        return a && b ? powers[logs[a]+logs[b]] : 0;
    }
};

static std::vector<W> factors(W n) {
    std::vector<W> ps;
    for (W d=2; d<=n/d; d+=(d==2?1:2)) {
        if (n%d) continue;
        ps.push_back(d);
        while (n%d==0) n/=d;
    }
    if (n>1) ps.push_back(n);
    return ps;
}

struct Extension {
    const Field& f;
    U t,n;
    Pair mul(Pair a, Pair b) const {
        U z=f.mul(a.second,b.second);
        return {f.sub(f.mul(a.first,b.first),f.mul(n,z)),
                f.add(f.add(f.mul(a.first,b.second),f.mul(a.second,b.first)),f.mul(t,z))};
    }
    Pair xpower(W e) const {
        Pair v={1,0}, a={0,1};
        while (e) {
            if (e&1) v=mul(v,a);
            e>>=1;
            if (e) a=mul(a,a);
        }
        return v;
    }
    bool primitive(W m, const std::vector<W>& ps) const {
        const Pair one={1,0};
        if (xpower(m)!=one) return false;
        for (W ell:ps) if (xpower(m/ell)==one) return false;
        return true;
    }
    bool empty(U u, U v) const {
        if ((!u && !v) || u==1 || v==1) return false;
        const W length=2*W(f.q)+3;
        if (f.k==1) {
            const W p=f.p, neg_n=p-n;
            const W reciprocal=~W(0)/p;
            for (W i=2;i<length;++i) {
                const W z=W(t)*v+neg_n*u;
                const W d=W((__uint128_t(z)*reciprocal)>>64);
                W w=z-d*p;
                if (w>=p) w-=p;
                if (w==1) return false;
                u=v;v=U(w);
            }
            return true;
        }
        for (W i=2;i<length;++i) {
            U w=f.sub(f.mul(t,v),f.mul(n,u));
            if (w==1) return false;
            u=v;v=w;
        }
        return true;
    }
};

struct Row { U q,p,k,h,t,n,u,v; };

static Row generate(U q,U p,U k,const std::vector<W>& factors) {
    std::mt19937_64 rng(W(q)*0x9e3779b97f4a7c15ULL+0x24f);
    auto sample=[&](){return U(rng()%q);};
    Field f(p,k,q);
    if (k>1) while (!f.install(sample())) {}
    W m=W(q)*q-1;
    for (;;) {
        Extension e{f,sample(),sample()};
        if (!e.t || !e.n || !e.primitive(m,factors)) continue;
        for (U j=0;j<128;++j) {
            U u=sample(),v=sample();
            if (e.empty(u,v)) return {q,p,k,f.modulus,e.t,e.n,u,v};
        }
    }
}

struct Power { U q,p,k; };
static std::vector<Power> prime_powers(U limit) {
    std::vector<bool> composite(limit+1);
    std::vector<Power> powers;
    for (U p=2;p<=limit;++p) if (!composite[p]) {
        if (W(p)*p<=limit) for (W h=W(p)*p;h<=limit;h+=p) composite[h]=true;
        for (W q=p, k=1;q<=limit;++k) {
            if (q>=7) powers.push_back({U(q),p,U(k)});
            if (q>limit/p) break;
            q*=p;
        }
    }
    std::sort(powers.begin(),powers.end(),[](Power a,Power b){return a.q<b.q;});
    return powers;
}

static void verify(Row r,Power expected,const std::vector<W>& fs) {
    require(r.q==expected.q && r.p==expected.p && r.k==expected.k,"missing or mislabelled prime power");
    require(r.t<r.q && r.n<r.q && r.u<r.q && r.v<r.q,"field coefficient out of range");
    Field f(r.p,r.k,r.q);
    require(f.install(r.h),"invalid base field presentation");
    Extension e{f,r.t,r.n};
    require(e.primitive(W(r.q)*r.q-1,fs),"quadratic element lacks the specified order");
    require(e.empty(r.u,r.v),"trace sequence lacks the required empty run");
}

int main(int argc,char** argv) {
    try {
        require(argc==4,"usage: verify_fifth_phases --generate|--verify LIMIT CERTIFICATE");
        std::string mode=argv[1];
        require(mode=="--verify" || mode=="--generate","unknown action");
        W end=std::stoull(argv[2]);
        require(end>=7 && end<=1048576,"supported finite range is 7 through 1048576");
        auto values=prime_powers(U(end));
        std::ofstream output;
        std::ifstream input;
        if (mode=="--generate") {output.open(argv[3]);require(bool(output),"cannot create certificate");}
        else {input.open(argv[3]);require(bool(input),"cannot read certificate");}
        U nprim=0,next=0;
        for (Power v:values) {
            auto fs=factors(W(v.q)*v.q-1);
            Row r{};
            if (mode=="--generate") {
                r=generate(v.q,v.p,v.k,fs);
                output<<r.q<<' '<<r.p<<' '<<r.k<<' '<<r.h<<' '<<r.t<<' '<<r.n<<' '<<r.u<<' '<<r.v<<'\n';
            } else {
                require(bool(input>>r.q>>r.p>>r.k>>r.h>>r.t>>r.n>>r.u>>r.v),"truncated certificate");
            }
            verify(r,v,fs);
            if (v.k==1) ++nprim; else ++next;
        }
        if (mode=="--verify") {std::string extra;require(!(input>>extra),"unexpected trailing row or field");}
        else {output.close();require(bool(output),"certificate write failed");}
        std::cout<<"{\"limit\":"<<end<<",\"prime_powers\":"<<values.size()
                 <<",\"primes\":"<<nprim<<",\"extensions\":"<<next<<"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';return 1;
    }
}
