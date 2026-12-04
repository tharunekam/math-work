#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

// Independent optimized implementation of the static/asymmetric finite model.
// Every numerical conclusion remains a model result, not a partition theorem.
struct Solver {
    int k, c, end;
    std::array<std::array<std::vector<int>,2>,3> h;
    std::unordered_set<std::uint64_t> dead;
    std::uint64_t calls=0;
    static constexpr int pair[3][2]={{0,1},{0,2},{1,2}};
    static constexpr int roles[3][2][2]={{{0,0},{1,0}},{{0,1},{2,0}},{{1,1},{2,1}}};
    Solver(int height,int cuts): k(height),c(cuts),end(2*c-1) {dead.reserve(4096);}
    int count(int s,int side) const{return side?(s/2):((s+1)/2);}
    int turn(int p,const std::array<unsigned char,3>& s) const {
        if(s[p]<end)return pair[p][s[p]%2];
        if(pair[p][1]==2 && s[1]==end && s[2]==end)return pair[p][0];
        return pair[p][1];
    }
    std::uint64_t code(const std::array<unsigned char,3>& s,
                       const std::array<unsigned char,6>& m) const {
        std::uint64_t z=0;
        for(auto x:s)z=(z<<7)|x;
        for(auto x:m)z=(z<<3)|x;
        return z;
    }
    bool dfs(const std::array<unsigned char,3>& s,
             const std::array<unsigned char,6>& m) {
        ++calls;
        if(s[0]==end && s[1]==end && s[2]==end)return true;
        auto key=code(s,m);
        if(dead.contains(key))return false;
        for(int a=0;a<3;++a){
            const auto&r=roles[a];
            if(turn(r[0][0],s)!=a || turn(r[1][0],s)!=a)continue;
            int n[2],cap=k;
            for(int j=0;j<2;++j){
                int p=r[j][0],b=r[j][1];
                n[j]=count(s[p],b);
                if(n[j]>0 && n[j]<c-b)cap=std::min(cap,h[p][b][n[j]-1]);
            }
            int gap=(n[0]||n[1])?cap:0;
            for(int mask:{3,1,2}){
                auto ns=s;auto nm=m;bool good=true;
                for(int j=0;j<2;++j){
                    int p=r[j][0],b=r[j][1],loc=2*a+j;
                    if(n[j]>0 && n[j]<c-b)nm[loc]=std::max<int>(nm[loc],gap);
                    if(mask&(1<<j)){
                        if(s[p]==end || s[p]%2!=b || (n[j] && nm[loc]!=h[p][b][n[j]-1])){
                            good=false;break;
                        }
                        ++ns[p];nm[loc]=0;
                    }
                }
                if(good && dfs(ns,nm))return true;
            }
        }
        dead.insert(key);return false;
    }
    bool solve(){dead.clear();calls=0;return dfs({0,0,0},{0,0,0,0,0,0});}
};

std::uint64_t power(int b,int n){std::uint64_t z=1;while(n--)z*=b;return z;}
std::vector<int> word(std::uint64_t n,int len,int alphabet){
    std::vector<int> a(len);
    for(int i=len-1;i>=0;--i){a[i]=1+n%alphabet;n/=alphabet;}
    return a;
}
void printword(const std::vector<int>& w){std::cout<<'[';for(size_t i=0;i<w.size();++i){if(i)std::cout<<',';std::cout<<w[i];}std::cout<<']';}
void printbad(const Solver&s){
    std::cout<<"{\"bad_profiles\":[";
    for(int p=0;p<3;++p){if(p)std::cout<<',';std::cout<<'[';printword(s.h[p][0]);std::cout<<',';printword(s.h[p][1]);std::cout<<']';}
    std::cout<<"]}"<<std::endl;
}
int main(int argc,char**argv){
    if(argc<4){std::cerr<<"usage: height_schedule static|asymbinary HEIGHT CUTS [limit]\n";return 2;}
    std::string mode=argv[1];int k=std::atoi(argv[2]),c=std::atoi(argv[3]);
    if(k<1 || k>7 || c<2 || c>60)return 2;
    std::uint64_t limit=argc>4?std::strtoull(argv[4],nullptr,10):~std::uint64_t(0);
    std::uint64_t checked=0,bad=0,allcalls=0,maxdead=0;
    Solver s(k,c);
    auto begin=std::chrono::steady_clock::now();
    if(mode=="static"){
        auto total=power(k,2*c-3);
        for(std::uint64_t t=0;t<total && checked<limit;++t){
            auto w=word(t,2*c-3,k);
            for(int p=0;p<3;++p){s.h[p][0]={w.begin(),w.begin()+c-1};s.h[p][1]={w.begin()+c-1,w.end()};}
            bool yes=s.solve();++checked;allcalls+=s.calls;maxdead=std::max<std::uint64_t>(maxdead,s.dead.size());
            if(!yes){++bad;printbad(s);}
        }
    }else if(mode=="asymbinary"){
        auto nx=power(k,c-1),ny=power(2,3*(c-2));
        for(std::uint64_t x=0;x<nx && checked<limit;++x){
            auto hx=word(x,c-1,k);
            for(int p=0;p<3;++p)s.h[p][0]=hx;
            for(std::uint64_t y=0;y<ny && checked<limit;++y){
                auto w=word(y,3*(c-2),2);
                for(int p=0;p<3;++p)s.h[p][1]={w.begin()+p*(c-2),w.begin()+(p+1)*(c-2)};
                bool yes=s.solve();++checked;allcalls+=s.calls;maxdead=std::max<std::uint64_t>(maxdead,s.dead.size());
                if(!yes){++bad;printbad(s);}
            }
        }
    }else return 2;
    auto ms=std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-begin).count();
    std::cout<<"{\"mode\":\""<<mode<<"\",\"height\":"<<k<<",\"cuts\":"<<c<<",\"checked\":"<<checked<<",\"bad\":"<<bad<<",\"calls\":"<<allcalls<<",\"max_dead_states\":"<<maxdead<<",\"elapsed_ms\":"<<ms<<"}"<<std::endl;
}
