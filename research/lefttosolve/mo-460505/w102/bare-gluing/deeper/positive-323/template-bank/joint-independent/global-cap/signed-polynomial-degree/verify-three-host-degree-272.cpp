// c++ -O3 -std=c++17 verify-three-host-degree-272.cpp -o triple272
// ./triple272 support19.tsv support29.tsv support21.tsv first_modulus last_modulus
#define main w102_unused_degree256_census
#include "verify-two-host-interpolation.cpp"
#undef main
#include <cstdint>
using U64=std::uint64_t;
using Sig=std::array<int,3>;
using Nodes=std::array<int,30>;
using CG=std::pair<const Ten,std::vector<Local>>;
struct Placed { const Local* row; Sig syndrome; };
struct Geometry {
    std::array<std::array<int,10>,3> positions{};
    std::array<unsigned,3> overlaps{};
    std::array<int,30> first{};
    Nodes axes{};
    int n=0;
    bool possible=true;
    Geometry(const std::array<const CG*,3>& group){
        for(int u=0;u<3;++u)for(int j=0;j<10;++j){
            const int d=group[u]->first[j];
            int k=0;while(k<n&&axes[k]!=d)++k;
            if(k==n){axes[n]=d;first[n]=u;++n;}
            positions[u][j]=k;
        }
        for(int u=0;u<3;++u)for(int v=u+1;v<3;++v){
            int shared=0;
            for(int a=0;a<10;++a)for(int b=0;b<10;++b)
                if(positions[u][a]==positions[v][b]){
                    overlaps[u]|=1u<<a;overlaps[v]|=1u<<b;++shared;
                }
            if(shared>1)possible=false;
        }
        if(possible&&(n<27||n>30))throw std::runtime_error("unexpected interpolation rank");
    }
};

int main(int argc,char**argv){
    if(argc!=6)throw std::runtime_error("three distinct required host TSVs and inclusive field interval");
    const int lo=std::stoi(argv[4]),hi=std::stoi(argv[5]);
    if(lo<1||lo>hi||hi>=order)throw std::runtime_error("invalid modulus bounds");
    for(int d=0;d<order;++d){int v=d;for(int j=0;j<7;++j){digits[d][j]=v%3;v/=3;}}
    auto original=originalData();
    auto L=readGroups(argv[1],original,515),R=readGroups(argv[2],original,696),S=readGroups(argv[3],original,823);
    std::vector<int> addition(order*order);
    for(int x=0;x<order;++x)for(int y=0;y<order;++y)
        addition[x*order+y]=(x+y)%3+3*addition[(x/3)*order+y/3];
    for(int p=lo;p<=hi;++p)if(irreducible(p)){
        Field slow(p);FastField f(slow,addition);
        Table anchors{{0,0}};for(auto [d,t]:original)anchors.emplace_back(f.square[d],t);
        const auto weights=f.weights(anchors);
        std::array<int,order> base{},van{};std::vector<int> free;
        for(int x=0;x<order;++x)if(f.smaller[x]==x){
            auto [a,b]=f.interpolate(anchors,weights,f.square[x]);
            base[x]=base[f.minus[x]]=a;van[x]=van[f.minus[x]]=b;
            if(x&&!original.count(x))free.push_back(x);
        }
        std::array<U64,31> geometryCounts{},degreePass{},valid{};
        std::map<int,U64> conflictAt;
        U64 physical=0;
        for(const auto& g0:L)for(const auto& g1:R)for(const auto& g2:S){
            const std::array<const CG*,3> group{&g0,&g1,&g2};
            const U64 raw=U64(g0.second.size())*g1.second.size()*g2.second.size();
            Geometry H(group);
            if(!H.possible){physical+=raw;continue;}
            std::array<std::vector<const Local*>,3> rows;
            for(int u=0;u<3;++u)for(const Local& row:group[u]->second){
                bool good=true;
                for(int j=0;j<10&&good;++j)if((H.overlaps[u]>>j&1u)&&row.value[j])good=false;
                if(good)rows[u].push_back(&row);
            }
            const U64 count=U64(rows[0].size())*rows[1].size()*rows[2].size();
            physical+=raw-count;
            if(!count)continue;
            const int n=H.n,ns=n-27;
            geometryCounts[n]+=count;
            Nodes z{},w{};
            std::array<Sig,30> factors{};
            for(int i=0;i<n;++i)z[i]=f.square[H.axes[i]];
            for(int i=0;i<n;++i){
                int den=1;
                for(int j=0;j<n;++j)if(i!=j)den=f.mult(den,f.sub(z[i],z[j]));
                w[i]=f.div(1,den);
                int c=w[i];
                for(int h=0;h<ns;++h){factors[i][h]=c;c=f.mult(c,z[i]);}
            }
            std::array<std::vector<Placed>,3> candidates;
            for(int u=0;u<3;++u)for(const Local* row:rows[u]){
                Sig s{};
                for(int j=0;j<10;++j){
                    int i=H.positions[u][j],d=H.axes[i];if(H.first[i]!=u)continue;
                    int r=f.div(f.sub(row->value[j],base[d]),van[d]);
                    for(int h=0;h<ns;++h)s[h]=f.add(s[h],f.mult(r,factors[i][h]));
                }
                candidates[u].push_back({row,s});
            }
            auto visit=[&](const std::array<const Placed*,3>& choice){
                ++degreePass[n];
                Nodes yw{},native{};
                for(int u=0;u<3;++u)for(int j=0;j<10;++j){
                    int i=H.positions[u][j],d=H.axes[i];
                    if(H.first[i]!=u)continue;
                    native[i]=choice[u]->row->value[j];
                    yw[i]=f.mult(w[i],f.div(f.sub(native[i],base[d]),van[d]));
                }
                auto value=[&](int x){
                    if(!van[x])return base[x];
                    int prod=1,sum=0;
                    for(int j=0;j<n;++j){
                        int delta=f.sub(f.square[x],z[j]);
                        if(!delta)return native[j];
                        prod=f.mult(prod,delta);sum=f.add(sum,f.div(yw[j],delta));
                    }
                    return f.add(base[x],f.mult(van[x],f.mult(prod,sum)));
                };
                for(int x:free){
                    int t=value(x);if(!t)continue;
                    if(value(f.add(x,t))!=t||value(f.sub(x,t))!=t){++conflictAt[x];return;}
                }
                ++valid[n];
                std::cerr<<"unresolved "<<p<<' '<<choice[0]->row->id<<' '<<choice[1]->row->id<<' '<<choice[2]->row->id<<'\n';
            };
            // Interpolate iff every weighted evaluation sum through exponent n-28 vanishes.
            std::map<Sig,std::vector<const Placed*>> by;
            for(const auto& v:candidates[2])by[v.syndrome].push_back(&v);
            for(const auto& a:candidates[0])for(const auto& b:candidates[1]){
                Sig target{};for(int h=0;h<ns;++h)target[h]=f.minus[f.add(a.syndrome[h],b.syndrome[h])];
                const auto bucket=by.find(target);
                if(bucket!=by.end())for(const auto* c:bucket->second)visit({&a,&b,c});
            }
        }
        U64 covered=physical;
        for(int n=27;n<=30;++n)covered+=geometryCounts[n];
        if(covered!=U64(515)*696*823)throw std::runtime_error("incomplete three-host coverage");
        U64 fail=0,pass=0;for(auto [x,v]:conflictAt)fail+=v;
        for(int n=27;n<=30;++n)pass+=degreePass[n]-valid[n];
        if(fail!=pass)throw std::runtime_error("mismatch tally");
        std::cout<<p<<' '<<physical;
        for(int n=27;n<=30;++n)std::cout<<' '<<geometryCounts[n]<<','<<degreePass[n]<<','<<valid[n];
        for(auto [x,v]:conflictAt)std::cout<<' '<<x<<':'<<v;
        std::cout<<std::endl;
    }
}
