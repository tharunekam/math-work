// Check the finite-prime certificate from exact cyclic decimal numerators modulo each witness.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

struct Row {
    int a, p, remainder, prefix, power10, scale_num, scale_den;
};
struct Cycle {
    std::vector<int> positions, edges;
    int repunit, numerator;
};
static int modpow(int a,int n,int p) {
    int result=1;
    while(n){if(n&1)result=result*a%p;a=a*a%p;n>>=1;}
    return result;
}
static int inverse_ten(int modulus) {
    for(int t=0;t<10;++t) if((1+t*modulus)%10==0) return (1+t*modulus)/10;
    throw std::runtime_error("ten not a unit");
}
// Independent state description: r is taken after the prefix including its bridge.
// The preceding periodic digit is recovered from the unique inverse of ten modulo d.
static Cycle get_cycle(int r,int d,int p,int inv_d) {
    int start=r,previous=int((int64_t(r)*inv_d)%d);
    int previous_digit=(10*previous)/d;
    Cycle c{{},{},0,0};int power=1;
    do {
        int digit=10*r/d,new_r=10*r%d;
        int delta=std::abs(digit-previous_digit);
        c.positions.push_back(r); c.edges.push_back(delta);
        c.numerator=(10*c.numerator+delta)%p;
        power=10*power%p;
        previous_digit=digit; r=new_r;
    } while(r!=start);
    c.repunit=(p+power-1)%p;
    return c;
}
static Row parse(int a,int q,int p,int d) {
    std::int64_t N=std::int64_t(a)*a,D=std::int64_t(2)*q*q;
    int sn=1,sd=1;
    while(N<D){N*=10;sd*=10;}
    while(N>=10*D){D*=10;sn*=10;}
    auto g=std::gcd(N,D);N/=g;D/=g;
    int last=N/D,rem=N%D, prefix=0,power=1;
    // Keep reading until the remainder is in the purely periodic denominator d.
    while(rem%(D/d)) {
        int digit=10*rem/D;
        rem=10*rem%D;prefix=(prefix*10+std::abs(digit-last))%p;power=10*power%p;last=digit;
    }
    // Read one more bridge, so both the preceding and following digit lie on the orbit.
    int digit=10*rem/D;rem=10*rem%D;
    prefix=(10*prefix+std::abs(last-digit))%p;power=10*power%p;
    if(rem%(D/d)) throw std::runtime_error("nonperiodic remainder");
    return {a,p,int(rem/(D/d)),prefix,power,sn,sd};
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    int bound=std::stoi(argv[1]);if(bound<1||bound>1000) return 2;
    std::ifstream in(argv[2],std::ios::binary);if(!in)return 2;
    std::vector<int> ps;
    for(int i=1009;ps.size()<127;++i){bool ok=true;for(int j=2;j*j<=i;++j)if(i%j==0)ok=false;if(ok)ps.push_back(i);}
    std::uint64_t certified=0,zero=0;
    for(int q=1;q<=bound;++q) {
        int d=q;while(d%2==0)d/=2;while(d%5==0)d/=5;d*=d;if(d==1)continue;
        std::vector<std::vector<Row>> groups(ps.size());
        for(int a=q;a<10*q;++a)if(std::gcd(a,q)==1){
            int w=in.get();if(w<0||w>int(ps.size()))throw std::runtime_error("bad witness index");
            if(w==0){
                // Their exact squared half-slopes are 8/9, 50/9 and 200/9.
                if(q!=3 || (a!=4&&a!=10&&a!=20))throw std::runtime_error("unsupported zero");
                ++zero;continue;
            }
            groups[w-1].push_back(parse(a,q,ps[w-1],d));
        }
        for(size_t wi=0;wi<groups.size();++wi) if(!groups[wi].empty()){
            int p=ps[wi],inv_p=inverse_ten(p),inv_d=inverse_ten(d);
            std::vector<int> numerators(d,-1);
            int repunit=-1;
            for(const auto& row:groups[wi]){
                int r=row.remainder;
                if(numerators[r]<0) {
                    Cycle c=get_cycle(r,d,p,inv_d);
                    if(repunit>=0 && repunit!=c.repunit)throw std::runtime_error("different unit periods");
                    repunit=c.repunit;
                    // Generate every rotated numerator in reverse by N_prev=(N_next+digit_prev*R)/10.
                    numerators[r]=c.numerator;
                    int next=c.numerator;
                    for(size_t i=c.positions.size();i>1;--i) {
                        next=(next+c.edges[i-1]*repunit)%p*inv_p%p;
                        numerators[c.positions[i-1]]=next;
                    }
                    if((next+c.edges[0]*repunit)%p*inv_p%p!=c.numerator)
                        throw std::runtime_error("reverse cycle failed");
                }
                const int top=(8*row.scale_num)%p*((row.prefix*repunit+numerators[r])%p)%p;
                const int bottom=row.scale_den*row.power10%p*repunit%p;
                if(modpow(top*bottom%p,(p-1)/2,p)!=p-1)
                    throw std::runtime_error("invalid nonsquare certificate at "+std::to_string(row.a)+"/"+std::to_string(q));
                ++certified;
            }
        }
    }
    if(in.get()!=EOF)throw std::runtime_error("trailing certificate bytes");
    std::cout<<"normalized slopes "<<certified+zero<<", nonsquare witnesses "<<certified<<", exact zeros "<<zero<<"\n";
}
