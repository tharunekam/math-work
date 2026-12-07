#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
constexpr int H=137,F=82,M=H-F;
using W=std::array<std::string,9>;using I=std::array<int,M>;using D=std::array<double,M>;
using LL=std::int64_t;
using P=std::array<int,H+1>;
P prod(const W& r,int n,int omit=-1){
    P a{};a[0]=1;
    for(int j=0;j<9;j++)if(j!=omit){
        P old=a;int w=j+1;
        for(int i=0;i<int(r[j].length())&&w*(i+1)<=n;i++){
            int d=w*(i+1);if(r[j][i]=='+')for(int k=d;k<=n;k++)a[k]+=old[k-d];else for(int k=d;k<=n;k++)a[k]-=old[k-d];
        }
    }return a;
}
struct Col{I v{};D w{};double norm=0;int start=0;};
struct Cut{I q{};LL radius=0;};
struct Model{
    std::vector<Col> cols;std::vector<Cut> cuts;std::array<D,M> C{};
    D white(const I& a) const{D z{};for(int i=0;i<M;i++){double v=a[i];for(int k=0;k<i;k++)v-=C[i][k]*z[k];z[i]=v/C[i][i];}return z;}
    static LL dot(const I& q,const I& a){LL t=0;for(int i=0;i<M;i++)t+=LL(q[i])*a[i];return t;}
    void build(const W& r,const P& par){
        cols.clear();cuts.clear();C={};std::array<P,9> Q;
        for(int j=0;j<9;j++)Q[j]=prod(r,M-1,j);
        for(int l=0;l<M;l++){
            int n=F+l+1;
            for(int j=0;j<9;j++)if(n%(j+1)==0){
                Col c;c.start=l;for(int i=l;i<M;i++)c.v[i]=Q[j][i-l];cols.push_back(c);
            }
            if(par[n]){Col c;c.start=l;c.v[l]=-1;cols.push_back(c);}
        }
        for(const auto&c:cols)for(int i=c.start;i<M;i++)if(c.v[i])
            for(int j=c.start;j<=i;j++)C[i][j]+=double(c.v[i])*c.v[j];
        for(int i=0;i<M;i++)C[i][i]+=.08;
        for(int i=0;i<M;i++)for(int j=0;j<=i;j++){double v=C[i][j];for(int k=0;k<j;k++)v-=C[i][k]*C[j][k];C[i][j]=i==j?std::sqrt(v):v/C[j][j];}
        for(auto&c:cols){c.w=white(c.v);for(double p:c.w)c.norm+=p*p;}
    }
    bool reject(const I& b){
        for(auto it=cuts.rbegin();it!=cuts.rend();++it)if(std::abs(dot(it->q,b))>it->radius)return true;
        D e=white(b);std::vector<double>s(cols.size(),0);
        for(int it=0;it<45;it++){
            for(size_t j=0;j<cols.size();j++){
                const auto&c=cols[j];double g=0;
                for(int i=c.start;i<M;i++)g+=c.w[i]*e[i];
                double h=std::max(-1.,std::min(1.,s[j]-g/c.norm))-s[j];
                if(h){s[j]+=h;for(int i=c.start;i<M;i++)e[i]+=h*c.w[i];}
            }
            if(it!=4&&it!=13&&it!=29&&it!=44)continue;
            D dir{};double scale=0;
            for(int i=M-1;i>=0;i--){double z=e[i];for(int k=i+1;k<M;k++)z-=C[k][i]*dir[k];dir[i]=z/C[i][i];scale=std::max(scale,std::abs(dir[i]));}
            if(scale<1e-15)return false;
            Cut cut;for(int i=0;i<M;i++)cut.q[i]=std::lround(dir[i]*1000/scale);
            for(const auto&c:cols)cut.radius+=std::abs(dot(cut.q,c.v));
            if(std::abs(dot(cut.q,b))>cut.radius){cuts.push_back(cut);if(cuts.size()>300)cuts.erase(cuts.begin());return true;}
        }return false;
    }
};
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::string line,old;P par{};par[0]=1;for(int w=1;w<=9;w++)for(int i=w;i<=H;i++)par[i]^=par[i-w];
    Model model;std::uint64_t total=0,open=0,groups=0;
    while(std::getline(std::cin,line)){
        size_t tab=line.find('\t');if(tab==line.npos)return 2;std::string tag=line.substr(0,tab);
        std::istringstream in(line.substr(tab+1));int unused;W r;if(!(in>>unused))return 2;
        for(int j=0;j<9;j++)if(!(in>>r[j])||int(r[j].size())!=F/(j+1))return 2;
        if(old!=tag){model.build(r,par);old=tag;++groups;}
        auto a=prod(r,H);I b{};for(int i=0;i<M;i++)b[i]=a[F+i+1];
        if(!model.reject(b)){std::cout<<line<<'\n';++open;}
        if(++total%20000==0)std::cerr<<total<<" "<<open<<" "<<groups<<"\n";
    }
    std::cerr<<"complete "<<total<<" "<<open<<" "<<groups<<"\n";return 0;
}
