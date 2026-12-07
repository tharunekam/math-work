#include <algorithm>
#include <algorithm>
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
constexpr std::array<int,12> adjacency{600,624,1200,1185,263,270,2179,332,2736,1283,2572,1344};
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

bool strictPair(const Sample& a,const Sample& b) {
    const Integer g=mixed(a,b),u=a.diagonal,v=b.diagonal;
    return g>0 || (g==0 && (u>0 || v>0)) || (g<0 && Wide(g)*g<Wide(u)*v);
}
bool strictTriangle(const Sample& a,const Sample& b,const Sample& c) {
    if(!certified(a,b,c))return false;
    Integer u=a.diagonal,v=b.diagonal,w=c.diagonal,l=mixed(a,b),m=mixed(a,c),n=mixed(b,c);
    if(l>=0 && m>=0 && n>=0)return u||v||w||l||m||n;
    Wide cof[3][3]={
      {Wide(v)*w-Wide(n)*n, Wide(m)*n-Wide(l)*w, Wide(l)*n-Wide(v)*m},
      {Wide(m)*n-Wide(l)*w, Wide(u)*w-Wide(m)*m, Wide(l)*m-Wide(u)*n},
      {Wide(l)*n-Wide(v)*m, Wide(l)*m-Wide(u)*n, Wide(u)*v-Wide(l)*l}};
    if(Wide(u)*cof[0][0]+Wide(l)*cof[0][1]+Wide(m)*cof[0][2])return true;
    for(auto &row:cof)if(row[0]||row[1]||row[2]){
        bool positive=row[0]>0 && row[1]>0 && row[2]>0;
        bool negative=row[0]<0 && row[1]<0 && row[2]<0;
        return !positive && !negative;
    }
    Integer rows[3][3]={{u,l,m},{l,v,n},{m,n,w}};
    for(auto &row:rows)if(row[0]||row[1]||row[2]){
        bool positive=row[0]>0 || row[1]>0 || row[2]>0;
        bool negative=row[0]<0 || row[1]<0 || row[2]<0;
        return !positive || !negative;
    }
    return false;
}
bool balanced(const Weight& v){
    int occupied=0;for(int i=0;i<12;i++)if(v[i])occupied|=1<<i;
    std::vector<int> reps,classes(12,-1);std::vector<Integer> totals;
    for(int i=0;i<12;i++)if(v[i]){
        std::size_t k=0;while(k<reps.size() && ((adjacency[reps[k]]^adjacency[i])&occupied))k++;
        if(k==reps.size()){reps.push_back(i);totals.push_back(0);}
        classes[i]=k;totals[k]+=v[i];
    }
    if(reps.size()!=5)return false;
    for(Integer x:totals)if(5*x!=mass(v))return false;
    std::array<int,5> labels{0,1,2,3,4};
    do {
        bool ok=true;
        for(int i=0;i<12;i++)if(v[i])for(int j=0;j<i;j++)if(v[j]){
            int gap=std::abs(labels[classes[i]]-labels[classes[j]]);
            if((gap==1||gap==4)!=bool(adjacency[i]&(1<<j)))ok=false;
        }
        if(ok)return true;
    }while(std::next_permutation(labels.begin(),labels.end()));
    return false;
}
unsigned word(std::istream& input){
    int a=input.get(), b=input.get();
    assert(a>=0 && b>=0);
    return unsigned(a+256*b);
}
struct Flags { std::uint64_t positive=0,pairwise=0,zero=0,interior=0; };
using Palette=std::array<Sample,64>;
bool palette_certificate(const std::array<int,3>& ids, const std::vector<Palette>& palettes,
                         const std::vector<Flags>& table,const std::vector<std::uint64_t>& dg) {
    auto n=palettes.size();
    auto between=[&](int i,int j){return table[ids[i]*n+ids[j]];};
    auto ab=between(0,1),bc=between(1,2),ac=between(0,2);
    if((ab.positive&bc.positive&ac.positive)&(dg[ids[0]]|dg[ids[1]]|dg[ids[2]]|~(ab.zero&bc.zero&ac.zero)))return true;
    auto possible=ab.pairwise&bc.pairwise&ac.pairwise;
    if(possible & ((ab.positive&bc.positive&(dg[ids[1]]|~ab.zero|~bc.zero|ac.interior))|
        (ab.positive&ac.positive&(dg[ids[0]]|~ab.zero|~ac.zero|bc.interior))|
        (bc.positive&ac.positive&(dg[ids[2]]|~bc.zero|~ac.zero|ab.interior)))) return true;
    while(possible) {
        int t=__builtin_ctzll(possible);possible&=possible-1;
        if(strictTriangle(palettes[ids[0]][t],palettes[ids[1]][t],palettes[ids[2]][t]))return true;
    }
    for(int h=0;h<3;h++) {
        int j=(h+1)%3,k=(h+2)%3;
        auto candidates=between(j,k).pairwise;
        while(candidates) {
            int t=__builtin_ctzll(candidates);candidates&=candidates-1;
            auto &a=palettes[ids[j]][t],&b=palettes[ids[k]][t];
            for(auto &c:palettes[ids[h]]) if(strictTriangle(a,b,c))return true;
        }
    }
    return false;
}

bool validFold(std::istream& input,unsigned mode,const std::array<int,3>& ids,const std::vector<Weight>& rays){
    const std::vector<std::pair<int,int>> vega{
        {0,2},{0,3},{1,3},{1,4},{2,4},{0,5},{0,8},{1,5},{1,8},{2,6},{2,9},{3,6},{3,9},
        {4,7},{4,10},{5,6},{6,7},{7,8},{8,9},{9,10},{5,10},{5,11},{7,11},{9,11},{11,12},{6,12},{8,12},{10,12}};
    std::array<int,12> map;
    for(int i=0;i<12;i++){
        map[i]=input.get();assert(map[i]>=0);
        bool present=rays[ids[0]][i]||rays[ids[1]][i]||rays[ids[2]][i];
        assert(present?map[i]<(mode==4?13:11):map[i]==255);
    }
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if((adjacency[i]&(1<<j)) && map[i]!=255 && map[j]!=255){
        int a=std::min(map[i],map[j]),b=std::max(map[i],map[j]);
        if(mode==4){if(std::find(vega.begin(),vega.end(),std::make_pair(a,b))==vega.end())return false;}
        else if(b-a<4||b-a>7)return false;
    }
    return true;
}
int main(int argc,char** argv) {
    assert(argc==4);
    std::ifstream capacities(argv[1]),palette_file(argv[2],std::ios::binary),exceptions(argv[3],std::ios::binary);
    assert(capacities && palette_file && exceptions);
    std::vector<Weight> rays;
    Weight row;
    int declared, dimension;
    capacities >> declared >> dimension;
    assert(dimension == 12);
    for(int expected : adjacency) {
        int actual; capacities >> actual; assert(capacities && actual == expected);
    }
    while(capacities>>row[0]) {
        for(int j=1;j<12;j++){capacities>>row[j];assert(capacities && row[j]>=0);}
        assert(row[0]>=0 && mass(row)>0 && mass(row)<=1000);
        rays.push_back(row);
    }
    int n=rays.size();assert(n==declared && (n==1765||n==1618||n==2426));
    std::vector<Palette> palettes(n);
    for(int i=0;i<n;i++) for(auto &sample:palettes[i]) sample=decode(rays[i],word(palette_file));
    assert(palette_file.peek()==EOF);
    std::vector<std::uint64_t> dg(n);std::vector<bool> pent(n);
    for(int i=0;i<n;i++){pent[i]=balanced(rays[i]);for(int z=0;z<64;z++)if(palettes[i][z].diagonal>0)dg[i]|=std::uint64_t(1)<<z;}
    std::vector<Flags> table(std::size_t(n)*n);
    for(int a=1;a<n;a++)for(int b=0;b<a;b++){
        Flags f;
        for(int t=0;t<64;t++){
            auto &x=palettes[a][t],&y=palettes[b][t];Integer c=mixed(x,y);
            if(!c)f.zero|=std::uint64_t(1)<<t;
            if(strictPair(x,y))f.interior|=std::uint64_t(1)<<t;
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
    std::uint64_t common=0,direct=0,split=0,folded=0;
    for(int i=2;i<n;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
        std::array<int,3> ids{i,j,k};assert(ids<=next);
        if(ids!=next){assert((pent[i]&&pent[j]&&pent[k])||palette_certificate(ids,palettes,table,dg));common++;continue;}
        unsigned mode=exceptions.get();assert(mode<=5);
        if(mode>=4){assert(validFold(exceptions,mode,ids,rays));folded++;advance();continue;}
        if(mode==0){
            auto x=decode(rays[i],word(exceptions)),y=decode(rays[j],word(exceptions)),z=decode(rays[k],word(exceptions));
            assert((pent[i]&&pent[j]&&pent[k])||strictTriangle(x,y,z));direct++;
        }else{
            int e=mode-1;auto &a=rays[ids[e]],&b=rays[ids[(e+1)%3]],&c=rays[ids[(e+2)%3]];
            unsigned p=exceptions.get(),q=exceptions.get();assert(p>0 && q>0 && p<=16 && q<=16);
            Weight m{};Integer g=0;
            for(int h=0;h<12;h++){m[h]=p*a[h]*mass(b)+q*b[h]*mass(a);g=std::gcd(g,m[h]);}
            for(auto &v:m)v/=g;
            // |entries| <= 29 S_i S_j; det terms use the product of three squared totals.
            assert(mass(m)<1000000);
            auto x=decode(a,word(exceptions)),y=decode(m,word(exceptions)),z=decode(c,word(exceptions));
            const bool pm=balanced(m), pc=pent[ids[(e+2)%3]];
            assert((pent[ids[e]]&&pm&&pc)||strictTriangle(x,y,z));
            auto x2=decode(m,word(exceptions)),y2=decode(b,word(exceptions)),z2=decode(c,word(exceptions));
            assert((pm&&pent[ids[(e+1)%3]]&&pc)||strictTriangle(x2,y2,z2));
            assert((pm&&pc)||strictPair(y,z)||strictPair(x2,z2));split++;
        }
        advance();
    }
    assert(next[0]==n && exceptions.peek()==EOF && common+direct+split+folded==std::uint64_t(n)*(n-1)*(n-2)/6);
    std::cout<<"generators "<<n<<" palette "<<common<<" direct "<<direct<<" split "<<split
             <<" folded "<<folded<<" total "<<(common+direct+split+folded)<<"\n";
}
