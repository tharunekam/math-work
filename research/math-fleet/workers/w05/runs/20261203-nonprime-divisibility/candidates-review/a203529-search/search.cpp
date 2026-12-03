#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

struct Power {int prime, exponent, value;};
int main(int argc,char**argv) {
    int N=argc>1?std::stoi(argv[1]):5000;
    if(N<1||N>100000) return 2;
    int limit=4*N+10;
    std::vector<int> spf(limit+1), primes;
    for(int i=2;i<=limit;i++){
        if(!spf[i]){spf[i]=i;primes.push_back(i);}
        for(auto p:primes){if(p>spf[i]||p>limit/i)break;spf[p*i]=p;}
    }
    std::vector<int> c;
    for(int i=1;c.size()<(size_t)N;i++)if(i==1||spf[i]!=i)c.push_back(i);
    std::vector<Power> powers;
    for(int p:primes) {
        if(p>N)break;
        for(int q=p,r=1;q<=2*c.back();r++) {
            powers.push_back({p,r,q});
            if(q>2*c.back()/p)break;
            q*=p;
        }
    }
    std::vector<long long> num(limit+1),den(limit+1),npow(limit+1),dpow(limit+1);
    std::vector<bool> failed(limit+1,false),powerfailed(limit+1,false);
    long long checked=0,pairChecks=0,rootFailures=0,hFailures=0,rootSmallest=1LL<<60,powSmallest=1LL<<60;
    for(int n=1;n<=N;n++){
        int a=c[n-1];
        for(int j=0;j<n-1;j++){
            int x=a+c[j];
            while(x>1){
                int p=spf[x], q=1;
                do {x/=p;q*=p;num[p]++;npow[q]++;} while(x!=1&&spf[x]==p);
            }
        }
        for(auto [p,r,q]:powers){
            if(q>=n)continue;
            long long inc=(n-1)/q;
            den[p]+=inc;dpow[q]+=inc;pairChecks++;
            const auto d=npow[q]-dpow[q];
            powSmallest=std::min(powSmallest,d);
            if(d<0) {
                hFailures++;
                if(!powerfailed[q]) {
                    std::cout<<"FIRST-H q="<<q<<" p="<<p<<" r="<<r<<" n="<<n<<" c="<<a
                             <<" num="<<npow[q]<<" den="<<dpow[q]<<" diff="<<d<<'\n';
                    powerfailed[q]=true;
                }
            }
        }
        for(int p:primes){
            if(p>=n)break;
            checked++;
            auto d=num[p]-den[p];
            rootSmallest=std::min(rootSmallest,d);
            if(d<0){
                rootFailures++;
                if(!failed[p]){
                    std::cout<<"FIRST-ROOT n="<<n<<" c="<<a<<" p="<<p
                             <<" num="<<num[p]<<" den="<<den[p]<<" gap="<<d<<std::endl;
                    for(auto [pp,r,q]:powers)if(p==pp&&q<=2*a)
                        std::cout<<" term q="<<q<<" pair="<<npow[q]<<" denominator="<<dpow[q]<<'\n';
                    failed[p]=true;
                }
            }
        }
    }
    std::cout<<"SUMMARY N="<<N<<" last_c="<<c.back()<<" prime_valuations="<<checked
             <<" prime_power_counts="<<pairChecks<<" root_deficits="<<rootFailures
             <<" power_deficits="<<hFailures<<" minimum_root_gap_with_nonzero_denominator="<<rootSmallest
             <<" minimum_power_gap_with_nonzero_denominator="<<powSmallest<<std::endl;
    return 0;
}
