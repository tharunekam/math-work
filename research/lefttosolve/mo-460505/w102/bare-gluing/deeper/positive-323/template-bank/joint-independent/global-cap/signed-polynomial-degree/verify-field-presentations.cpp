// Run: c++ -std=c++17 -O2 verify-field-presentations.cpp -o /tmp/w102-fields
//      /tmp/w102-fields > /tmp/w102-field-changes.tsv
// Each line is modulus, origin flag (1 means f(0)=0), degree, dimension.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int order = 2187;
constexpr int period = order - 1;
constexpr int observations = 109;
using Word = std::array<int,7>;
std::array<Word,order> digits;

int mod3(int value) { return (value % 3 + 3) % 3; }
int number(const Word& a) {
    int v = 0;
    for (int j = 6; j >= 0; --j) v = 3*v + a[j];
    return v;
}
int plus(int a, int b, int sign = 1) {
    Word v{};
    for (int i = 0; i < 7; ++i) v[i] = mod3(digits[a][i] + sign*digits[b][i]);
    return number(v);
}

std::map<int,int> originalData() {
    const std::array<std::string,9> h = { "010000","000010","211222","001000","100000","011111","000000","000100","000001" };
    const int phases[] = {2,2,0,2,0,1,0,0,1};
    const std::vector<std::string> triples = {
      "018","238","458","678","027","147","367","587","034","154","274","684",
      "046","136","286","576","053","123","463","783","065","185","245","375",
      "071","261","351","481","082","172","342","562","160","250","380","470"};
    auto site = [&](int i,int delta) { return 3*std::stoi(h[i],nullptr,3)+(phases[i]+delta)%3; };
    std::map<int,int> table{{1,0}};
    for (const auto& tri : triples) {
        int x[] = {site(tri[0]-'0',0),site(tri[1]-'0',0),site(tri[2]-'0',1)};
        int t = plus(x[0],plus(x[1],x[2]));
        for (int j=1; j<3; ++j) for (int i=0; i<j; ++i) {
            int d = plus(x[i],x[j],-1);
            int axis = std::min(d,plus(0,d,-1));
            if (!table.emplace(axis,t).second) throw std::runtime_error("duplicate original axis");
        }
    }
    if (table.size()!=observations) throw std::runtime_error("original cardinality");
    return table;
}

bool irreducible(int modulus) {
    // A reducible degree-seven polynomial has a monic factor of degree at most three.
    for (int degree=1, size=3; degree<=3; ++degree,size*=3) {
        for (int factor=0; factor<size; ++factor) {
            std::array<int,8> r{};
            std::copy(digits[modulus].begin(),digits[modulus].end(),r.begin()); r[7]=1;
            for (int k=7; k>=degree; --k) {
                const int high=mod3(r[k]);
                for (int i=0; i<degree; ++i) r[k-degree+i]-=high*digits[factor][i];
            }
            bool divides=true;
            for (int i=0;i<degree;++i) if (mod3(r[i])) divides=false;
            if (divides) return false;
        }
    }
    return true;
}

struct Field {
    Word modulus;
    std::array<int,order> theta, trace;
    explicit Field(int p) : modulus(digits[p]) {
        for (int y=0;y<order;++y) {
            Word z{};
            for (int k=0;k<7;++k)
                z[k]=mod3((k?digits[y][k-1]:0)-digits[y][6]*modulus[k]);
            theta[y]=number(z);
        }
        Word basisTrace{};
        for (int i=0,coordinate=1;i<7;++i,coordinate*=3) {
            int y=coordinate;
            for (int j=0;j<7;++j) {
                // Trace is the trace of the linear operator "multiply by y".
                basisTrace[i]+=digits[y][j];
                y=theta[y];
            }
        }
        for (int y=0;y<order;++y) {
            int s=0;
            for (int i=0;i<7;++i) s+=basisTrace[i]*digits[y][i];
            trace[y]=s%3;
        }
    }
    int multiply(int a,int b) const {
        std::array<int,13> c{};
        for (int i=0;i<7;++i) if (digits[a][i])
            for (int j=0;j<7;++j) c[i+j]+=digits[a][i]*digits[b][j];
        for (int k=12;k>=7;--k) {
            int u=mod3(c[k]);
            for (int i=0;i<7;++i) c[k-7+i]-=u*modulus[i];
        }
        Word v{}; for(int i=0;i<7;++i) v[i]=mod3(c[i]);
        return number(v);
    }
};

struct TritVector {
    std::array<std::uint64_t,2> one{},two{};
    void set(int j,int v) {
        if(v==1) one[j/64]|=std::uint64_t(1)<<(j%64);
        if(v==2) two[j/64]|=std::uint64_t(1)<<(j%64);
    }
    int pivot() const {
        for(int i=0;i<2;++i) if(auto u=one[i]|two[i]) return 64*i+__builtin_ctzll(u);
        return -1;
    }
    bool isTwo(int j) const { return (two[j/64]>>(j%64))&1u; }
    void add(const TritVector& v,bool subtract) {
        for(int i=0;i<2;++i) {
            auto a=one[i],b=two[i],c=subtract?v.two[i]:v.one[i],d=subtract?v.one[i]:v.two[i];
            auto az=~(a|b),bz=~(c|d);
            one[i]=(az&c)|(a&bz)|(b&d);
            two[i]=(az&d)|(b&bz)|(a&c);
        }
    }
};
struct Basis {
    std::array<TritVector,observations> pivotRows{};
    std::array<bool,observations> occupied{};
    int rank=0;
    void insert(TritVector x) {
        for(;;) {
            int j=x.pivot(); if(j<0)return;
            if(!occupied[j]) {
                if(x.isTwo(j))x.one.swap(x.two);
                occupied[j]=true; pivotRows[j]=x; ++rank; return;
            }
            x.add(pivotRows[j],!x.isTwo(j));
        }
    }
};

int main() {
    for(int n=0;n<order;++n) {
        int r=n; for(int i=0;i<7;++i){digits[n][i]=r%3;r/=3;}
    }
    const auto data=originalData();
    std::vector<int> X;
    std::array<TritVector,7> observed;
    TritVector one;
    for(auto [x,y]:data) {
        int j=int(X.size());
        X.push_back(x);one.set(j,1);
        for(int i=0;i<7;++i)observed[i].set(j,digits[y][i]);
    }
    std::vector<std::array<int,3>> orbits;
    std::array<bool,order> visited{};
    for(int e=2;e<=period;e+=2) if(!visited[e]) {
        int t=e,maximal=e,length=0;
        do {visited[t]=true;maximal=std::max(maximal,t);++length;
            t=3*t%period;if(!t)t=period;
        }while(t!=e);
        orbits.push_back({maximal,e,length});
    }
    std::sort(orbits.begin(),orbits.end());
    int checked=0;
    for(int p=1;p<order;++p) if(irreducible(p)) {
        ++checked;
        Field field(p);
        std::array<std::array<int,12>,observations> powers{};
        for(int k=0;k<observations;++k) {
            powers[k][0]=X[k];
            for(int b=1;b<12;++b) powers[k][b]=field.multiply(powers[k][b-1],powers[k][b-1]);
        }
        std::array<Basis,4> basis{};
        for(int j:{1,3})for(auto v:observed)basis[j].insert(v);
        basis[2].insert(one);basis[3].insert(one);
        int prev[2]={0,0};
        for(auto [bound,e,len]:orbits) {
            std::array<TritVector,7> columns{};
            int many=len==1?1:7;
            for(int k=0;k<observations;++k) {
                int y=1;
                for(int b=0;b<12;++b) if((e>>b)&1) y=field.multiply(y,powers[k][b]);
                for(int j=0;j<many;++j){columns[j].set(k,field.trace[y]);y=field.theta[y];}
            }
            for(int j=0;j<many;++j)for(auto& b:basis)b.insert(columns[j]);
            for(int j=0;j<2;++j) {
                int dim=7+basis[2*j].rank-basis[2*j+1].rank;
                if(dim!=prev[j])std::cout<<p<<' '<<(1-j)<<' '<<bound<<' '<<dim<<'\n';
                prev[j]=dim;
            }
            if(prev[0]==7&&prev[1]==7)break;
        }
        if(prev[0]!=7||prev[1]!=7)throw std::runtime_error("not all projections interpolated");
    }
    if(checked!=312)throw std::runtime_error("irreducible count");
}
