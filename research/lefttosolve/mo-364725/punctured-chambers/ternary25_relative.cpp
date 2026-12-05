// Verify actual private row charts using ordinary binary echelon and exact
// Bareiss determinants. Input: n, t, s, signed relative index, then n facets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Row=std::array<std::int64_t,25>;
using Mask=std::uint32_t;

std::int64_t det(std::vector<Row> a,int n) {
    int sign=1;
    std::int64_t previous=1;
    for(int j=0;j<n-1;++j) {
        int p=j;
        while(p<n && !a[p][j]) ++p;
        if(p==n) return 0;
        if(p!=j) {std::swap(a[p],a[j]);sign=-sign;}
        for(int i=j+1;i<n;++i) for(int h=j+1;h<n;++h) {
            auto value=a[j][j]*a[i][h]-a[i][j]*a[j][h];
            if(value%previous) throw std::runtime_error("nonexact division");
            a[i][h]=value/previous;
        }
        previous=a[j][j];
    }
    return sign*a[n-1][n-1];
}

struct Cofactors {int apex,seed; std::int64_t d1,d2; std::vector<Mask> selected;};

std::vector<Cofactors> solve(std::vector<Mask> F,Mask t,Mask s,int index) {
    F.erase(std::find(F.begin(),F.end(),t));
    int n=F.size();
    std::map<Mask,Row> rows;
    for(int j=0;j<n;++j) {
        int sign=1;
        for(Mask b=F[j];b;b&=b-1) {
            rows[F[j]^(b&-b)][j]=sign;
            sign=-sign;
        }
    }
    std::vector<Cofactors> out;
    for(Mask b=t&s;b;b&=b-1) {
        auto bit=b&-b;
        auto first=t^bit, second=s^bit;
        std::vector<Mask> eligible;
        for(auto const& [r,row]:rows)
            if(!(r&bit) && r!=first && r!=second) eligible.push_back(r);
        for(int seed=0;seed<20;++seed) {
            if(seed) {std::mt19937 rng(seed);std::shuffle(eligible.begin(),eligible.end(),rng);}
            std::array<Mask,25> echelon{};
            std::vector<Mask> selected;
            std::vector<Row> square;
            for(Mask r:eligible) {
                auto const& row=rows[r]; Mask w=0;
                for(int j=0;j<n;++j) if(row[j]) w|=Mask(1)<<j;
                while(w) {
                    int j=std::countr_zero(w);
                    if(!echelon[j]) {echelon[j]=w;selected.push_back(r);square.push_back(row);break;}
                    w^=echelon[j];
                }
            }
            if(int(selected.size())!=n-1) break;
            square.push_back(rows.at(first));auto a=det(square,n);
            square.back()=rows.at(second);auto c=det(square,n);
            if(std::abs(a)==std::abs(index) && std::abs(c)==3) {
                out.push_back({std::countr_zero(bit),seed,a,c,selected});
                break;
            }
        }
    }
    return out;
}

int whole_book_mode() {
    for(std::string line;std::getline(std::cin,line);) {
        std::istringstream in(line);int owner,rank,h;Mask central;
        if(!(in>>owner>>rank>>central>>h) || h<2 || h>12 || rank<1 || rank>2) return 2;
        std::vector<Mask> holes(h),F;
        for(auto& t:holes) if(!(in>>t)) return 2;
        for(Mask t;in>>t;) if(t!=holes[0]) F.push_back(t);
        int n=F.size(), kernel=h-rank;
        if(n!=24||kernel<0||kernel>n) return 2;
        std::map<Mask,Row> rows;
        for(int j=0;j<n;++j) {
            int sign=1;
            for(Mask b=F[j];b;b&=b-1) {rows[F[j]^(b&-b)][j]=sign;sign=-sign;}
        }
        std::cout<<owner<<' '<<central<<' '<<holes[0]<<' '<<rank<<' '<<h;
        for(Mask b=central;b;b&=b-1) {
            Mask bits=b&-b;
            std::vector<Mask> seam,private_rows;
            for(auto q:holes) seam.push_back(q^bits);
            for(auto const& [r,row]:rows)
                if(!(r&bits)&&std::find(seam.begin(),seam.end(),r)==seam.end()) private_rows.push_back(r);
            bool success=false;
            for(int seed=0;seed<10&&!success;++seed) {
                if(seed) { std::mt19937 rng(seed);std::shuffle(private_rows.begin(),private_rows.end(),rng); }
                std::array<Mask,25> echelon{};
                std::vector<Mask> selected;
                std::vector<Row> square;
                for(Mask r:private_rows) {
                    Mask w=0;for(int j=0;j<n;++j)if(rows[r][j])w|=Mask(1)<<j;
                    while(w) {
                        int j=std::countr_zero(w);
                        if(!echelon[j]) {echelon[j]=w;selected.push_back(r);square.push_back(rows[r]);break;}
                        w^=echelon[j];
                    }
                }
                if(int(selected.size())!=n-kernel) throw std::runtime_error("relative binary rank mismatch");
                std::int64_t d=0;
                std::vector<std::int64_t> values;
                for(Mask part=0;part<(1u<<h);++part) if(std::popcount(part)==kernel) {
                    auto chart=square;
                    for(int j=0;j<h;++j)if((part>>j)&1u)chart.push_back(rows.at(seam[j]));
                    auto val=det(chart,n);
                    values.push_back(val);
                    d=std::gcd(d,std::abs(val));
                }
                if(d==1) {
                    std::cout<<" | "<<std::countr_zero(bits)<<' '<<seed<<" rows";
                    for(auto r:selected)std::cout<<' '<<r;
                    std::cout<<" minors";for(auto val:values)std::cout<<' '<<val;
                    success=true;
                }
            }
            if(!success)std::cout<<" | pending "<<std::countr_zero(bits);
        }
        std::cout<<'\n';
    }
    return 0;
}

int main(int argc, char** argv) {
    if(argc==2 && std::string(argv[1])=="--whole-book") return whole_book_mode();
    if(argc!=1) return 2;
    for(std::string line;std::getline(std::cin,line);) {
        std::istringstream in(line);int owner,n,index;Mask t,s;
        if(!(in>>owner>>n>>t>>s>>index)||n>25||n<3) return 2;
        std::vector<Mask> F(n);
        for(auto& f:F) if(!(in>>f) || std::popcount(f)!=4) return 2;
        auto charts=solve(F,t,s,index);
        std::cout<<owner<<' '<<t<<' '<<s<<' '<<index<<' '<<charts.size();
        for(auto& c:charts) {
            std::cout<<" | "<<c.apex<<' '<<c.seed<<' '<<c.d1<<' '<<c.d2;
            for(auto r:c.selected) std::cout<<' '<<r;
        }
        std::cout<<'\n';
    }
}
