#include "field-poly.hpp"
#include <numeric>

static Word mulbits(Word a, Word b) {
    Word v = 0;
    for (; b; b >>= 1, a <<= 1) if (b & 1) v ^= a;
    return v;
}

static Word powbits(Word a, unsigned k) {
    Word v=1;
    while (k) {
        if (k&1) v=mulbits(v,a);
        k>>=1;
        if (k) a=mulbits(a,a);
    }
    return v;
}

static Elem evaluate(const Field& f, Word coefficients, Elem x) {
    Elem y=0;
    for (int j=12; j>=0; --j) y=f.mul(y,x)^((coefficients>>j)&1);
    return y;
}

static Poly remove_root(const Field& f,const Poly& p,Elem t) {
    Poly q(p.size()-1);
    q.back()=p.back();
    for (int i=int(p.size())-2;i>0;--i) q[i-1]=p[i]^f.mul(t,q[i]);
    if (p[0]!=f.mul(t,q[0])) throw std::runtime_error("linear factor");
    return q;
}

int main() {
    const Word A=mulbits(powbits(3,2),powbits(7,5)),B=powbits(31,3);
    int m;
    Word low;
    while (std::cin>>m>>low) {
        const Word N=(Word(1)<<m)-1;
        if (N%5==0) continue;
        const Field f{m,low,N};
        Word d=1;
        for (Word j=0;j<5;++j) if ((3+j*N)%5==0) { d=(3+j*N)/5; break; }
        d%=N; if(!d)d=N;
        const unsigned upper=m%2?8:12;
        unsigned maximum=0;
        Word y=0,tries=0;
        std::vector<Word> witness;
        if (m<=18) {
            std::vector<Word> powers(N+1);
            std::vector<unsigned> counts(N+1);
            for(Word x=0;x<=N;++x)powers[x]=Word(f.power(x,d));
            for(Word x=0;x<=N;++x)++counts[powers[x]^powers[x^1]];
            y=std::max_element(counts.begin(),counts.end())-counts.begin();
            maximum=counts[y];
            for(Word x=0;x<=N;++x)if((powers[x]^powers[x^1])==y)witness.push_back(x);
        } else {
            std::mt19937_64 rng(31052026ULL+397*m);
            for(tries=1;tries<=100000;++tries) {
                const Elem w=sample(f,rng);
                const Elem den=evaluate(f,B,w);
                if(!den)continue;
                const Elem target=f.mul(evaluate(f,A,w),f.power(den,N-1));
                if(target==0||target==1)continue;
                Poly p(13);
                for (unsigned j=0;j<13;++j)p[j]=((A>>j)&1)^(((B>>j)&1)?target:0);
                p=monic(f,p);
                Poly split{0,1};
                for(int j=0;j<m;++j)split=square(f,split,p);
                add(split,Poly{0,1}); split=gcd(f,p,split);
                if(split.size()!=upper+1)continue;
                while(split.size()>1) {
                    std::vector<Elem> tags;
                    roots(f,split,rng,tags);
                    if(tags.empty())return 3;
                    for(Elem z:tags) {
                        split=remove_root(f,split,z);
                        const Elem x=f.power(1^f.power(z,5),N-1);
                        witness.push_back(Word(x));
                    }
                }
                std::sort(witness.begin(),witness.end());
                maximum=witness.size();
                y=Word(f.power(witness[0],d)^f.power(witness[0]^1,d));
                break;
            }
        }
        if(maximum>upper || !maximum || witness.size()!=maximum ||
           std::adjacent_find(witness.begin(),witness.end())!=witness.end())return 4;
        for(Word x:witness)if((f.power(x,d)^f.power(x^1,d))!=y)return 5;
        std::cout<<m<<" "<<low<<" "<<d<<" "<<maximum<<" "<<y<<" "<<tries;
        for(Word x:witness)std::cout<<" "<<x;
        std::cout<<"\n"<<std::flush;
    }
}
