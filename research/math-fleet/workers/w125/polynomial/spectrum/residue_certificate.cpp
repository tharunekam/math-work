// Produce and verify one finite-field nonsquareness witness for each surviving input row.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

static int power(int a,int n,int p) {
    int result=1;
    for (;n>0;n/=2,a=(a*a)%p) if (n%2) result=result*a%p;
    return result;
}
static bool prime(int p) {
    if(p<2) return false;
    for(int i=2;i*i<=p;++i) if(p%i==0) return false;
    return true;
}
struct Input {
    int a,r,scale_num,scale_den;
    std::string prefix;
    int witness=-1;
};
static Input initial(int a,int q,int d) {
    int n=a*a, den=2*q*q,sn=1,sd=1;
    if(n<den) {n*=10;sd=10;} else if(n>=10*den) {den*=10;sn=10;}
    int gcd=std::gcd(n,den);n/=gcd;den/=gcd;
    int divisor=den,mu2=0,mu5=0;
    while(divisor%2==0) {divisor/=2;++mu2;}
    while(divisor%5==0) {divisor/=5;++mu5;}
    if(divisor!=d) throw std::runtime_error("tail denominator mismatch");
    int rem=n%den,prev=n/den;
    std::string prefix;
    for(int j=0;j<std::max(mu2,mu5);++j) {
        int curr=(10*rem)/den; rem=10*rem%den;
        prefix.push_back(char('0'+std::abs(prev-curr)));prev=curr;
    }
    if(rem%(den/d)) throw std::runtime_error("bad tail reduction");
    int r=rem/(den/d),next=(10*r)/d;
    prefix.push_back(char('0'+std::abs(prev-next)));
    return {a,r,sn,sd,prefix};
}
// In the purely periodic rational r/d, W(r) is the fractional decimal value
// of differences between the first and second tail digit, second and third, etc.
static int orbit_value(int r,int d,int p,std::vector<int>& cached) {
    if(cached[r]!=-2) return cached[r];
    int start=r,word=0,power10=1;
    std::vector<int> states,edges;
    do {
        int u=10*r/d,next=10*r%d,v=10*next/d,edge=std::abs(u-v);
        states.push_back(r);edges.push_back(edge);
        word=(10*word+edge)%p;power10=10*power10%p;
        r=next;
    } while(r!=start);
    if(power10==1) {
        for(int s:states) cached[s]=-1;
        return -1;
    }
    int value=word*power((p+power10-1)%p,p-2,p)%p;
    for(size_t i=0;i<states.size();++i) {
        cached[states[i]]=value;
        value=(10*value+p-edges[i])%p;
    }
    if(value!=cached[start]) throw std::runtime_error("orbit failed to close");
    return cached[start];
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    int limit=std::stoi(argv[1]); if(limit>1000 || limit<=0) return 2;
    std::ofstream out(argv[2],std::ios::binary); if(!out) return 2;
    std::vector<int> primes;
    for(int p=1009;primes.size()<127;++p) if(prime(p)) primes.push_back(p);
    std::vector<std::vector<bool>> qr;
    for(int p:primes) {
        std::vector<bool> residues(p);
        for(int x=0;x<p;++x) residues[x*x%p]=true;
        qr.push_back(std::move(residues));
    }
    for(int q=1;q<=limit;++q) {
        int m=q; while(m%2==0) m/=2;while(m%5==0)m/=5;if(m==1) continue;
        int d=m*m;
        std::vector<Input> inputs;
        for(int a=q;a<10*q;++a) if(std::gcd(a,q)==1) {
            inputs.push_back(initial(a,q,d));
            if(q==3 && (a==4 || a==10 || a==20)) inputs.back().witness=0;
        }
        int unknown=0;
        for(size_t i=0;i<primes.size();++i) {
            int p=primes[i];std::vector<int> cache(d,-2);unknown=0;
            for(auto& row:inputs) if(row.witness<0) {
                int W=orbit_value(row.r,d,p,cache);
                if(W<0) {++unknown;continue;}
                int part=0,dec=1;
                for(char c:row.prefix) {part=(part*10+c-'0')%p;dec=10*dec%p;}
                int value=(8*row.scale_num)*(part+W)%p;
                // The quotient A/B and product A*B have the same quadratic character.
                value=(value*(row.scale_den*dec%p))%p;
                if(!qr[i][value]) row.witness=int(i)+1;
                else ++unknown;
            }
            if(!unknown) break;
        }
        if(unknown) throw std::runtime_error("no obstruction found: q="+std::to_string(q));
        int used=0,zero=0;
        for(const auto& row:inputs) {
            if(row.witness==0) ++zero; else used=std::max(used,row.witness);
            out.put(static_cast<char>(row.witness));
        }
        std::cout<<q<<','<<inputs.size()<<','<<zero<<','<<used<<'\n'<<std::flush;
    }
    if(!out.good()) return 3;
}
