#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <set>
#include <vector>

using U=std::uint64_t;
using W=unsigned __int128;
bool prime(U);
struct Score { unsigned value; U n; bool operator<(const Score& a) const { return value != a.value ? value<a.value : n<a.n; } };
int main(int argc,char** argv) {
    if(argc!=9)return 2;
    U H=std::stoull(argv[1]),L=std::stoull(argv[2]),M=std::stoull(argv[3]),r=std::stoull(argv[4]);
    int parity=std::stoi(argv[5]),board=std::stoi(argv[6]),large=std::stoi(argv[7]),keep=std::stoi(argv[8]);
    if(H>9000000000000000000ULL||L<5||L>H||M%2||r>=M||r%2!=U(parity)||board<1||large<2||large>4096||keep<1)return 2;
    std::vector<U> fib{1,2};while(W(fib.back())+fib[fib.size()-2]<=H)fib.push_back(fib.back()+fib[fib.size()-2]);
    std::set<U> shifts;
    for(U a:fib)for(U b:fib){W x=W(a)+W(b)*b;if(x<=H-3&&(a%2||b%2)&&U(x)%2!=U(parity))shifts.insert(U(x));}
    std::vector<U> active;for(U x:shifts)if(std::gcd((r+M-x%M)%M,M)==1)active.push_back(x);
    U start=L<=r?r:r+U((W(L-r)+M-1)/M)*M;
    if(start>H)return 2;
    U length=1+(H-start)/M;
    std::vector<int> primes;
    for(int d=2;d<=large;++d)if(prime(d)&&M%d)primes.push_back(d);
    std::vector<std::vector<unsigned short>> hits;
    for(int q:primes) {
        std::vector<unsigned short> hh(q),hist(q);
        for(U x:active)++hist[x%q];
        for(int j=0;j<q;++j)hh[j]=hist[(start%q+(M%q)*j)%q];
        hits.push_back(std::move(hh));
    }
    auto lower=[](const Score& a,const Score& b){return b<a;};
    std::priority_queue<Score,std::vector<Score>,decltype(lower)> selected(lower);
    std::vector<unsigned> score(board);
    for(U base=0;base<length;base+=board) {
        int m=std::min<U>(board,length-base);
        std::fill(score.begin(),score.begin()+m,0);
        for(int i=0;i<int(primes.size());++i){
            int q=primes[i],j=int(base%q),x=0;
            const auto& h=hits[i];
            while(x<m){int run=std::min(q-j,m-x);for(int z=0;z<run;++z)score[x+z]+=h[j+z];x+=run;j=0;}
        }
        for(int j=0;j<m;++j){
            Score t{score[j],start+(base+j)*M};
            if(int(selected.size())<keep)selected.push(t);
            else if(selected.top()<t){selected.pop();selected.push(t);}
        }
    }
    std::vector<Score> ranked;while(!selected.empty()){ranked.push_back(selected.top());selected.pop();}
    std::sort(ranked.rbegin(),ranked.rend());
    unsigned minimum=100000;U min_n=0;unsigned examined=0;
    for(const Score& t:ranked) {
        unsigned count=0;
        for(U x:shifts){if(x>t.n-3||count>=minimum)break;count+=prime(t.n-x);}
        ++examined;
        if(count<minimum){
            minimum=count;min_n=t.n;
            std::cout<<"record "<<min_n<<" "<<count<<" "<<t.value<<" "<<examined<<'\n'<<std::flush;
            if(!count)return 1;
        }
    }
    std::cout<<"summary "<<parity<<" "<<L<<" "<<H<<" "<<M<<" "<<r<<" "<<length<<" "
             <<primes.size()<<" "<<active.size()<<" "<<examined<<" "<<minimum<<" "<<min_n
             <<" "<<ranked.front().value<<" "<<ranked.back().value<<'\n';
}
