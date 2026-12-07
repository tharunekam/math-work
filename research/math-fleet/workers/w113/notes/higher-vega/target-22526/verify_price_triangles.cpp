#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using Integer = std::int64_t;
using Wide = __int128_t;
using Weight = std::array<Integer,12>;
constexpr std::array<int,12> adjacency{184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664};
struct Sample {
    Weight half, neighborhood;
    Integer total, diagonal;
};
Integer mass(const Weight& w) {
    return std::accumulate(w.begin(), w.end(), Integer(0));
}
Integer product(const Weight& a,const Weight& b) {
    return std::inner_product(a.begin(),a.end(),b.begin(),Integer(0));
}
Sample decode(const Weight& w,unsigned code) {
    unsigned mask=code/13,pivot=code%13;
    assert(mask<4096 && !(mask & (1U<<pivot)));
    Weight y{}, neighborhood{};
    for(unsigned i=0;i<12;i++) if(mask&(1U<<i)) y[i]=2*w[i];
    Integer t=mass(w);
    if(pivot<12) y[pivot]=t-mass(y);
    assert(mass(y)==t);
    for(int i=0;i<12;i++) {
        assert(0<=y[i] && y[i]<=2*w[i]);
        for(int j=0;j<12;j++) if(adjacency[i]&(1<<j)) neighborhood[i]+=y[j];
    }
    Integer slack=4*t*t-25*product(y,neighborhood);
    assert(slack>=0);
    return {y,neighborhood,t,slack};
}
Integer mixed(const Sample& a,const Sample& b) {
    return 4*a.total*b.total-25*product(a.half,b.neighborhood);
}
bool binary(Integer a,Integer b,Integer c) {
    return c>=0 || Wide(a)*b>=Wide(c)*c;
}
// Pairwise copositivity and the determinant, after eliminating a pivot incident to two negative entries.
bool certified(const Sample& a,const Sample& b,const Sample& c) {
    Integer u=a.diagonal,v=b.diagonal,w=c.diagonal;
    Integer l=mixed(a,b),m=mixed(a,c),n=mixed(b,c);
    if(!binary(u,v,l)||!binary(u,w,m)||!binary(v,w,n)) return false;
    if((l<0)+(m<0)+(n<0)<=1) return true;
    if(l<0 && m<0 && Wide(u)*n>=Wide(l)*m) return true;
    if(l<0 && n<0 && Wide(v)*m>=Wide(l)*n) return true;
    if(m<0 && n<0 && Wide(w)*l>=Wide(m)*n) return true;
    Wide determinant=Wide(u)*v*w+2*Wide(l)*m*n-Wide(u)*n*n-Wide(v)*m*m-Wide(w)*l*l;
    return determinant>=0;
}
unsigned word(std::istream& input){
    int a=input.get(), b=input.get();
    assert(a>=0 && b>=0);
    return unsigned(a+256*b);
}
struct Flags { std::uint64_t positive=0,pairwise=0; };
using Palette=std::array<Sample,64>;
bool palette_certificate(const std::array<int,3>& ids, const std::vector<Palette>& palettes,
                         const std::vector<Flags>& table) {
    auto n=palettes.size();
    auto between=[&](int i,int j){return table[ids[i]*n+ids[j]];};
    auto ab=between(0,1),bc=between(1,2),ac=between(0,2);
    if(ab.positive&bc.positive&ac.positive) return true;
    auto possible=ab.pairwise&bc.pairwise&ac.pairwise;
    if(possible & ((ab.positive&bc.positive)|(ab.positive&ac.positive)|(bc.positive&ac.positive))) return true;
    while(possible) {
        int t=__builtin_ctzll(possible);possible&=possible-1;
        if(certified(palettes[ids[0]][t],palettes[ids[1]][t],palettes[ids[2]][t]))return true;
    }
    for(int h=0;h<3;h++) {
        int j=(h+1)%3,k=(h+2)%3;
        auto candidates=between(j,k).pairwise;
        while(candidates) {
            int t=__builtin_ctzll(candidates);candidates&=candidates-1;
            auto &a=palettes[ids[j]][t],&b=palettes[ids[k]][t];
            for(auto &c:palettes[ids[h]]) if(certified(a,b,c))return true;
        }
    }
    return false;
}
int main(int argc,char** argv) {
    assert(argc==4);
    std::ifstream capacities(argv[1]),palette_file(argv[2],std::ios::binary),exceptions(argv[3],std::ios::binary);
    assert(capacities && palette_file && exceptions);
    std::vector<Weight> rays;
    Weight row;
    while(capacities>>row[0]) {
        for(int j=1;j<12;j++){capacities>>row[j];assert(capacities && row[j]>=0);}
        assert(row[0]>=0 && mass(row)>0 && mass(row)<=1000);
        rays.push_back(row);
    }
    int n=rays.size();assert(n==1087||n==1348);
    std::vector<Palette> palettes(n);
    for(int i=0;i<n;i++) for(auto &sample:palettes[i]) sample=decode(rays[i],word(palette_file));
    assert(palette_file.peek()==EOF);
    std::vector<Flags> table(std::size_t(n)*n);
    for(int a=1;a<n;a++)for(int b=0;b<a;b++){
        Flags f;
        for(int t=0;t<64;t++){
            auto &x=palettes[a][t],&y=palettes[b][t];Integer c=mixed(x,y);
            if(c>=0)f.positive|=std::uint64_t(1)<<t;
            if(binary(x.diagonal,y.diagonal,c))f.pairwise|=std::uint64_t(1)<<t;
        }
        table[a*n+b]=table[b*n+a]=f;
    }
    std::array<int,3> next{};
    auto advance=[&](){
        if(exceptions.peek()==EOF)next={n,n,n};
        else for(int &i:next)i=word(exceptions);
    };
    advance();
    std::uint64_t common=0,direct=0,split=0;
    for(int i=2;i<n;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
        std::array<int,3> ids{i,j,k};assert(ids<=next);
        if(ids!=next){assert(palette_certificate(ids,palettes,table));common++;continue;}
        unsigned mode=exceptions.get();assert(mode<=3);
        if(mode==0){
            auto x=decode(rays[i],word(exceptions)),y=decode(rays[j],word(exceptions)),z=decode(rays[k],word(exceptions));
            assert(certified(x,y,z));direct++;
        }else{
            int e=mode-1;auto &a=rays[ids[e]],&b=rays[ids[(e+1)%3]],&c=rays[ids[(e+2)%3]];
            unsigned p=exceptions.get(),q=exceptions.get();assert(p>0 && q>0 && p<=16 && q<=16);
            Weight m{};Integer g=0;
            for(int h=0;h<12;h++){m[h]=p*a[h]*mass(b)+q*b[h]*mass(a);g=std::gcd(g,m[h]);}
            for(auto &v:m)v/=g;
            // |entries| <= 29 S_i S_j; det terms use the product of three squared totals.
            assert(mass(m)<1000000);
            auto x=decode(a,word(exceptions)),y=decode(m,word(exceptions)),z=decode(c,word(exceptions));
            assert(certified(x,y,z));
            auto x2=decode(m,word(exceptions)),y2=decode(b,word(exceptions)),z2=decode(c,word(exceptions));
            assert(certified(x2,y2,z2));split++;
        }
        advance();
    }
    assert(next[0]==n && exceptions.peek()==EOF && common+direct+split==std::uint64_t(n)*(n-1)*(n-2)/6);
    std::cout<<"generators "<<n<<" palette "<<common<<" direct "<<direct<<" split "<<split
             <<" total "<<(common+direct+split)<<"\n";
}
