// Exact cyclic minimum profiles, by a transfer matrix and by literal decimal inputs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using Counts=std::array<U,11>;
using States=std::array<Counts,100>;
static std::array<Counts,19> matrix() {
    std::array<Counts,19> result{};
    for(int first=0;first<100;++first){
        States x{}; x[first][0]=1;
        for(int n=1;n<=18;++n){
            States y{};
            for(int s=0;s<100;++s)for(int c=0;c<10;++c){
                if(s%10<std::min(s/10,c))continue;
                int v=10*(s%10)+c, delta=(n%2?11-c:c);
                for(int r=0;r<11;++r)y[v][(r+delta)%11]+=x[s][r];
            }
            x=y;
            if(!(n%2))for(int r=0;r<11;++r)result[n][r]+=x[first][r];
        }
    }
    return result;
}
static Counts literal(int n){
    int size=1;for(int i=0;i<n;++i)size*=10;
    std::vector<bool> seen(size);
    for(int x=0;x<size;++x){
        std::array<int,6>d{};int t=x;
        for(int i=0;i<n;++i){d[i]=t%10;t/=10;}
        int m=0;
        for(int i=n-1;i>=0;--i)m=10*m+std::min(d[i],d[(i+1)%n]);
        seen[m]=true;
    }
    Counts ans{};
    for(int x=0;x<size;++x)if(seen[x])++ans[x%11];
    return ans;
}
int main(){
    const auto hist=matrix();
    std::cout<<"[\n";
    for(int n=2;n<=18;n+=2){
        if(n<=6 && literal(n)!=hist[n])throw std::runtime_error("literal digit enumeration mismatch");
        U all=0;for(U c:hist[n])all+=c;
        if(n!=2)std::cout<<",\n";
        std::cout<<"{\"period\":"<<n<<",\"all_physical\":"<<all<<",\"pole_at_11\":"<<all-hist[n][0]<<",\"residue_counts\":[";
        for(int j=0;j<11;++j){if(j)std::cout<<',';std::cout<<hist[n][j];}
        std::cout<<"],\"literal_all_inputs\":"<<(n<=6?"true":"false")<<"}";
    }
    std::cout<<"\n]\n";
}
