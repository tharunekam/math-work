#include <algorithm>
#include <iostream>
#include <vector>

int main(int argc,char**argv) {
    int N=argc>1?std::stoi(argv[1]):100000;
    if(N<1||N>100000)return 2;
    std::vector<bool> prime(4*N+11,true);
    prime[0]=prime[1]=false;
    for(int i=2;i*i<(int)prime.size();i++)if(prime[i])
        for(int j=i*i;j<(int)prime.size();j+=i)prime[j]=false;
    std::vector<int> c;
    for(int v=1;(int)c.size()<N;v++)if(!prime[v])c.push_back(v);
    long long tests=0, failures=0, primes_required=0, min_delta=1ll<<60;
    for(int p=2;p<N;p++)if(prime[p]){
        primes_required+=N-p;
        for(long long q=p;q<N;q*=p){
            std::vector<int> bins(q);
            // The next nonprime is strictly larger; moving quotient boundaries avoids division.
            long long pairs=0,need=0;
            int base=0, nextBoundary=q, denominator_increment=0;
            for(int j=0;j<N;j++){
                int v=c[j];
                while(v>=base+q)base+=q;
                int a=v-base;
                pairs+=bins[a?q-a:0];
                ++bins[a];
                if(j==nextBoundary){denominator_increment++;nextBoundary+=q;}
                need+=denominator_increment;
                if(need) {
                    tests++;
                    auto delta=pairs-need;min_delta=std::min(min_delta,delta);
                    if(delta<0){
                        failures++;
                        if(failures<=50)
                            std::cout<<"H-negative n="<<j+1<<" p="<<p<<" q="<<q<<" pairs="<<pairs<<" denominator="<<need<<std::endl;
                    }
                }
            }
        }
    }
    std::cout<<"N="<<N<<" last_c="<<c.back()<<" nonzero_power_tests="<<tests<<" minimum_gap="<<min_delta
             <<" per_power_deficits="<<failures;
    if(!failures)std::cout<<" prime_valuations_certified_nonnegative_by_R1="<<primes_required;
    std::cout<<std::endl;
    return 0;
}
