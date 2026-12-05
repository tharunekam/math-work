#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

struct Path { int a, u; std::array<int,5> delta; };
struct Prime {
    int p;
    std::vector<int> powers;
    std::vector<std::uint8_t> square;
};
void paths(std::vector<Path>& all, const std::array<bool,10>& last_ok,
           int depth, int last, Path br) {
    constexpr std::array<int,5> high_to_low{2,4,1,2,1};
    if (depth == 5) {
        if (last_ok[last]) { br.u=last; all.push_back(br); }
        return;
    }
    for (int next=0;next<10;++next) {
        if (std::abs(next-last)!=high_to_low[depth]) continue;
        br.delta[4-depth]=next-last;
        paths(all,last_ok,depth+1,next,br);
    }
}
int main(int argc,char** argv) {
    if (argc!=4) return 1;
    int period=std::stoi(argv[1]), limit=std::stoi(argv[2]);
    std::vector<Prime> primes;
    for (int p=2;p<=limit;++p) {
        bool prime=true;
        for (int d=2;d*d<=p;++d) if(p%d==0) {prime=false;break;}
        if (!prime) continue;
        std::vector<int> powers(period);
        int n=1;
        for(int i=0;i<period;++i){ powers[i]=n;n=(10*n)%p;}
        if(n!=1) continue;
        std::vector<std::uint8_t> square(2*p);
        for(int k=0;k<p;++k) square[(k*k)%p]=square[p+(k*k)%p]=1;
        primes.push_back({p,powers,square});
    }
    // Low three input digits coincide since the two low output digits vanish.
    // Triangular residues modulo 1000 repeat after 2000 indices.
    std::array<bool,10> ok{};
    for(int n=0;n<2000;++n) {
        int t=(n*(n+1)/2)%1000;
        if(t%111==0)ok[t/111]=true;
    }
    std::vector<Path> words;
    for(int a=1;a<=9;++a) paths(words,ok,0,a,Path{a,0,{}});
    std::uint64_t triples=0,pairs=0;
    std::ofstream out(argv[3],std::ios::binary);
    std::vector<std::uint8_t> result((period*period*period+7)/8);
    std::vector<int> base(primes.size());
    for(int s=0;s<period;++s) {
        // Assemble the free leading term directly for all heads and widths.
        std::vector<std::vector<int>> head(10,std::vector<int>(primes.size()*period));
        for(int a=1;a<=9;++a)
            for(size_t h=0;h<primes.size();++h)
                for(int w=0;w<period;++w) {
                    const Prime& z=primes[h];
                    head[a][w*primes.size()+h]=8*a*z.powers[(2*s+w)%period]%z.p;
                }
        for(int r=0;r<period;++r) {
            std::vector<bool> valid(period,false);
            for(const Path& br : words) {
                for(size_t h=0;h<primes.size();++h) {
                    const Prime& z=primes[h];
                    std::array<int,5> power{r,2*r,s,r+s,2*s};
                    int value=9-8*br.u;
                    for(int i=0;i<5;++i)value+=80*br.delta[i]*z.powers[power[i]%period];
                    base[h]=(value%z.p+z.p)%z.p;
                }
                for(int w=0;w<period;++w) {
                    if (valid[w])continue;
                    const int* heads=head[br.a].data()+w*primes.size();
                    size_t h=0;
                    while(h<primes.size() && primes[h].square[base[h]+heads[h]])++h;
                    if(h==primes.size()) valid[w]=true;
                }
            }
            int count=0;
            for(int w=0;w<period;++w)if(valid[w]){
                ++count;
                int bit=(r*period+s)*period+w;
                result[bit/8]|=std::uint8_t(1U<<(bit%8));
            }
            triples+=count;if(count)++pairs;
        }
    }
    out.write(reinterpret_cast<const char*>(result.data()),result.size());
    std::cout<<"period "<<period<<" limit "<<limit<<" paths "<<words.size()<<" pairs "<<pairs<<" triples "<<triples<<" primes";
    for (const Prime& z:primes)std::cout<<" "<<z.p;
    std::cout<<" digits";
    for (int u=0;u<10;++u)if(ok[u])std::cout<<" "<<u;
    std::cout<<"\n";
}
