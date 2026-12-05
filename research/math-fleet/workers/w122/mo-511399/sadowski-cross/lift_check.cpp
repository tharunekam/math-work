// Check the prime-divisor conditions using receiver index outermost and donor residues inside it.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
struct Modulus {int p;std::vector<char> qr;std::vector<int> b,c,x;};
int mod(I x,int p){int r=static_cast<int>(x%p);return r<0?r+p:r;}
Modulus init(int p,int section,int L,bool column) {
    assert(p>2 && p%2);
    for(int f=2;f*f<=p;++f)assert(p%f);
    Modulus m{p,std::vector<char>(p),{},{},{}};
    for(int i=0;i<p;++i)m.qr[mod(I(i)*i,p)]=1;
    for(int side=0;side<2;++side){
    const int seed=column && side==1?47:4,initial_s=seed==47?274:27;
    int t=seed%p,s=initial_s%p,tn=mod(1057LL*seed+184LL*initial_s+736,p),sn=mod(6072LL*seed+1057LL*initial_s+4232,p);
    const std::array<int,4> start{t,s,tn,sn};
    int period=0;
    do {
        int h1=mod((16LL*t+20)*t+5,p);
        int h2=mod((mod((144LL*t+276)*t,p)+157LL)*t+24,p);
        std::array<int,5> marks{t,mod(4LL*t+1,p),mod((21LL*t+13-3LL*s)*((p+1)/2),p),
                mod((21LL*t+13+3LL*s)*((p+1)/2),p),mod(I(h1)*h2,p)};
        if(side==0){m.b.push_back(mod(12LL*t+7,p));m.c.push_back(mod((12LL*t+19)*t+8,p));}
        else m.x.push_back(marks[section]);
        const int T=mod(2114LL*tn-t+1472,p),S=mod(2114LL*sn-s,p);
        t=tn;s=sn;tn=T;sn=S;
        ++period;assert(period<=L);
    }while(std::array<int,4>{t,s,tn,sn}!=start);
    assert(L%period==0);
    }
    return m;
}
int main() {
    int column,cases;
    if(!(std::cin>>column>>cases))return 2;
    for(int row=0;row<cases;++row){
        int q,section,nprime;I expect;
        std::cin>>q>>section>>nprime>>expect;
        int L=2520*q;std::vector<Modulus> mods;
        for(int i=0;i<nprime;++i){int p;std::cin>>p;mods.push_back(init(p,section,L,column!=0));}
        I surviving=0;
        for(int j=0;j<L;++j)for(int n=1;n<q;++n){
            int k=column?2520*n-1:j+2520*n;
            bool ok=true;
            for(const auto& m:mods){
                const unsigned rid=static_cast<unsigned>(j)%static_cast<unsigned>(m.b.size());
                const unsigned did=static_cast<unsigned>(k)%static_cast<unsigned>(m.x.size());
                const I x=m.x[did];const I b=m.b[rid],c=m.c[rid];
                const int f=mod(((1+x)*mod(1+x*b,m.p)%m.p)*mod(1+x*c,m.p),m.p);
                if(!m.qr[f]) {ok=false;break;}
            }
            if(ok)++surviving;
        }
        assert(surviving==expect);
        std::cout<<q<<' '<<section<<' '<<surviving<<'\n';
    }
}
