#include <gmpxx.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

// For P+1 <= 2^B count every previously verified terminal at or below the supplied certified height,
// and every larger exponent pair that survives only small-prime divisibility.
int main(int argc, char **argv) {
    if (argc != 6) return 2;
    const int knownBits=std::stoi(argv[4]), knownCount=std::stoi(argv[5]);
    const int B = std::stoi(argv[2]), Q = std::stoi(argv[3]);
    if (knownBits < 2048 || knownBits > B || knownCount < 1 || B < 2048 || B > 12000 || Q < 53 || Q > 1000000) return 2;
    std::vector<mpz_class> powers{1};
    mpz_class limit = mpz_class(1) << B;
    while (powers.back()*53 <= limit) powers.push_back(powers.back()*53);
    const int V = int(powers.size())-1;
    std::vector<std::vector<unsigned char>> good(V+1,std::vector<unsigned char>(B+1));
    std::vector<int> dyadic(B+1);
    for (int u=1; u<=B; ++u) {
        mpz_class two=mpz_class(1)<<u;
        dyadic[u]=int(std::upper_bound(powers.begin(),powers.end(),two)-powers.begin())-1;
    }
    for (int v=0;v<=V;++v) {
        const int span=mpz_sizeinbase(powers[v].get_mpz_t(),2)-1;
        // 53^v is never a power of two when v>0.
        for (int u=1;u<=B-span-(v!=0);++u) {
            if (u+span+(v!=0)>knownBits && (v==0 || std::gcd(u,v)==1)) good[v][u]=1;
        }
    }
    std::vector<bool> prime(std::max(Q,B)+1,true);
    prime[0]=prime[1]=false;
    for (int q=2;q*q<int(prime.size());++q)
        if (prime[q]) for(int m=q*q;m<int(prime.size());m+=q)prime[m]=false;
    for (int u=1;u<=B;++u) if(!prime[u])good[0][u]=0;
    std::vector<int> head(Q+1), next(B+1);
    for(int q=3;q<=Q;q+=2) if(prime[q] && q!=53) {
        std::fill(head.begin(),head.begin()+q,0);
        int inv=1;
        for(int u=1;u<=B;++u){
            inv=(inv+(inv%2)*q)/2; next[u]=head[inv];head[inv]=u;
        }
        int r=1;
        for(int v=0;v<=V;++v){
            for(int u=head[r];u!=0;u=next[u])good[v][u]=0;
            r=(53*r)%q;
        }
    }
    std::ifstream f(argv[1]);
    std::string line;
    int old=0;
    while(std::getline(f,line)){
        if(line.empty()||line[0]=='{')continue;
        std::istringstream ss(line);int u,v;
        if(!(ss>>u>>v)||v<0||v>V||u<1||u>B)return 3;
        if (good[v][u] || (powers[v]<<u)> (mpz_class(1)<<knownBits)) return 3;
        good[v][u]=1;++old;
    }
    if(old!=knownCount)return 4;
    std::vector<long long> byBits(B+1),byCost(B+1);
    for(int v=0;v<=V;++v){
        const int ceilLog=int(mpz_sizeinbase(powers[v].get_mpz_t(),2))-1+(v!=0);
        for(int u=1;u+ceilLog<=B;++u) if(good[v][u]){
            ++byBits[u+ceilLog];byCost[u+ceilLog]+=dyadic[u];
        }
    }
    long long count=0,sum=0;int last=0;long long lastBound=0;
    for(int b=0;b<=B;++b){
        count+=byBits[b];sum+=byCost[b];
        if(b<knownBits)continue;
        long long bound=count*dyadic[b]-sum;
        if(bound<16777216){last=b;lastBound=bound;}
        if(b%256==0||b==B)std::cout<<b<<" "<<count<<" "<<bound<<"\n";
    }
    std::cout<<"last "<<last<<" "<<lastBound<<"\n";
}
