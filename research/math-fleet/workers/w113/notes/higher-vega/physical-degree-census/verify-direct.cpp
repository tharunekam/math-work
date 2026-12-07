#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using Wide = __int128_t;
using Vector = std::array<int,16>;
constexpr std::int64_t square_scale=10000000000000LL;
struct Half { Vector y{}, neighbors{}; };

bool adjacent(int i,int j){
    if(i>j)std::swap(i,j);
    if(i==j)return false;
    if(j<8)return 3<=j-i && j-i<=5;
    if(i<8)return j<14 && (j-8)%3==i/3;
    if(j<14)return j-i==1 || j-i==5;
    return i<14 ? (i-8)%2==j-14 : i==14 && j==15;
}

int main(int argc,char** argv){
    assert(argc==4);
    int mask=std::stoi(argv[1]);
    std::ifstream v(argv[2]),p(argv[3]);
    assert(v && p);
    int n,k;v>>n>>k;
    assert(n>0 && n<=25000 && 0<k && k<=16);
    Vector nbr{};
    std::vector<int> sites;
    for(int j=0;j<16;j++)if(mask>>j&1)sites.push_back(j);
    assert(sites.size()==std::size_t(k));
    for(int i=0;i<k;i++){
        v>>nbr[i];assert(v);
        for(int j=0;j<k;j++)assert(bool(nbr[i]>>j&1)==adjacent(sites[i],sites[j]));
    }
    int count,squares;p>>count>>squares;
    assert(p && count>0 && count<=250 && squares>=0 && squares<=250);
    std::vector<int> tickets(count);
    std::vector<Vector> orders(count);
    std::int64_t total=0;
    for(int r=0;r<count;r++){
        p>>tickets[r];assert(tickets[r]>0);total+=tickets[r];
        int seen=0;
        for(int j=0;j<k;j++){int h;p>>h;assert(p&&0<=h&&h<k);orders[r][j]=h;seen|=1<<h;}
        assert(seen==(1<<k)-1);
    }
    assert(total<=100000000);
    std::vector<std::int64_t> coefficients(squares);
    std::vector<std::vector<int>> directions(n,std::vector<int>(squares));
    Wide absolute=0;
    for(int l=0;l<squares;l++){
        p>>coefficients[l];assert(coefficients[l]>=0 && coefficients[l]<=square_scale);
        int maximum=0;
        for(int i=0;i<n;i++){p>>directions[i][l];assert(p && std::abs(directions[i][l])<=10000);maximum=std::max(maximum,std::abs(directions[i][l]));}
        absolute+=Wide(coefficients[l])*maximum*maximum;
    }
    assert(absolute<=100000000000000000LL);
    std::vector<int> mass(n);
    std::vector<std::vector<Half>> halves(n,std::vector<Half>(count));
    for(int i=0;i<n;i++){
        Vector w{};
        for(int j=0;j<k;j++){v>>w[j];assert(v&&0<=w[j]&&w[j]<=100000);}
        int m=std::accumulate(w.begin(),w.end(),0);assert(0<m&&m<=100000);mass[i]=m;
        for(int r=0;r<count;r++){
            auto &h=halves[i][r];int need=m;
            for(int j=0;j<k;j++){int a=orders[r][j];h.y[a]=std::min(2*w[a],need);need-=h.y[a];}
            assert(need==0);
            for(int j=0;j<k;j++){
                assert(0<=h.y[j]&&h.y[j]<=2*w[j]);
                for(int a=0;a<k;a++)if(nbr[j]>>a&1)h.neighbors[j]+=h.y[a];
            }
        }
    }
    std::string trailing;assert(!(v>>trailing) && !(p>>trailing));
    std::int64_t pairs=0;
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        Wide physical=0;
        for(int r=0;r<count;r++){
            std::int64_t edge=0;
            for(int a=0;a<k;a++)edge+=std::int64_t(halves[i][r].y[a])*halves[j][r].neighbors[a];
            physical+=Wide(tickets[r])*edge;
        }
        std::int64_t correction=0;
        for(int l=0;l<squares;l++)correction+=coefficients[l]*directions[i][l]*directions[j][l];
        Wide scale=4*Wide(total)*mass[i]*mass[j], denominator=scale*square_scale;
        Wide gap=denominator-25*physical*square_scale-scale*correction;
        assert(gap>=(denominator+99999)/100000);
        pairs++;
    }
    std::cout<<n<<" "<<count<<" "<<squares<<" "<<pairs<<"\n";
}
