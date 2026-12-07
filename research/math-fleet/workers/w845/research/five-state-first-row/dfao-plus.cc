#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using U=std::uint64_t;
constexpr int N=137,low=19,mid=31,gate=43;
using Coef=std::array<int,N+1>;
using Log=std::array<U,N+1>;
struct Gate {
    Coef parity{},rough{};std::array<std::unordered_set<U>,3> hashes;
    std::vector<unsigned char> allowed;
    std::unordered_map<std::uint32_t,bool> midCache;
    static U combine(U h,U x){
        x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;x^=x>>31;
        return (h^x)*0x9e3779b97f4a7c15ULL;
    }
    void targets(int n,Coef&a,Log&v,U h){
        U old=0;for(int j=1;j<n;j++)old-=U(a[j])*v[n-j];
        for(int s=-parity[n];s<=parity[n];s+=2){a[n]=s;v[n]=old+U(n)*U(s);
            U next=rough[n]?combine(h,v[n]):h;
            if(n==low||n==mid||n==gate)hashes[n==low?0:n==mid?1:2].insert(next);
            if(n<gate)targets(n+1,a,v,next);
        }
    }
    U word_hash(U word,int end)const{
        Log v{};Coef a{};U h=0;
        for(int n=1;n<=end;n++){
            a[n]=(word>>(n-1)&1)?-1:1;
            U x=U(n)*U(a[n]);for(int j=1;j<n;j++)x-=U(a[j])*v[n-j];v[n]=x;
            if(rough[n])h=combine(h,x);
        }return h;
    }
    Gate():allowed(1u<<low){
        parity[0]=1;for(int w=1;w<=9;w++)for(int n=w;n<=N;n++)parity[n]^=parity[n-w];
        for(int n=1;n<=N;n++)rough[n]=std::gcd(n,210)==1;
        Coef a{};Log v{};targets(1,a,v,0);
        for(unsigned w=0;w<allowed.size();w++)allowed[w]=hashes[0].count(word_hash(w,low))!=0;
    }
    bool pass(U w){
        if(!allowed[w&((1u<<low)-1)])return false;
        auto p=std::uint32_t(w&0x7fffffffU);auto it=midCache.find(p);
        if(it==midCache.end())it=midCache.emplace(p,bool(hashes[1].count(word_hash(p,mid)))).first;
        if(!it->second)return false;
        return hashes[2].count(word_hash(w,gate));
    }
};
struct Search{
    Gate&g;int base,states,dirMode;std::vector<int>T;std::uint64_t graphs=0,labels=0,passes=0,visited=0;
    std::unordered_set<std::string> deep;
    int maxDepth=0;std::string longest;
    explicit Search(Gate& z,int b,int s,int mode):g(z),base(b),states(s),dirMode(mode),T(b*s){}
    void target_walk(int n,Coef&a,Log&v,const Log&fixed,int&height){
        visited++;U old=0;for(int j=1;j<n;j++)old-=U(a[j])*v[n-j];
        for(int s=-g.parity[n];s<=g.parity[n];s+=2){
            a[n]=s;v[n]=old+U(n)*U(s);
            if(g.rough[n]&&v[n]!=fixed[n])continue;
            height=std::max(height,n);
            if(n<N&&height<N)target_walk(n+1,a,v,fixed,height);
        }
    }
    int state_at(int n,int mode)const{
        if(mode==1){int s=0;while(n){s=T[base*s+n%base];n/=base;}return s;}
        int ds[16],k=0;while(n){ds[k++]=n%base;n/=base;}
        int s=0;
        // Binary MSD words can start at the state after their compulsory leading 1.
        if(base==2)--k;
        while(k)s=T[base*s+ds[--k]];return s;
    }
    void emit(int used){
        graphs++;
        U indicator[12]={};for(int n=1;n<=gate;n++)indicator[state_at(n,dirMode)]|=U(1)<<(n-1);
        U w[4096];w[0]=0;
        for(unsigned mask=0;mask<(1u<<used);mask++){
            if(mask)w[mask]=w[mask&(mask-1)]|indicator[__builtin_ctz(mask)];labels++;
            if(!g.pass(w[mask]))continue;
            passes++;std::string word;word.reserve(N);
            for(int n=1;n<=N;n++)word+=(mask>>state_at(n,dirMode)&1)?'-':'+';
            if(!deep.insert(word).second)continue;
            Coef a{};Log f{},v{};
            for(int n=1;n<=N;n++){
                a[n]=word[n-1]=='-'?-1:1;U x=U(n)*U(a[n]);
                for(int j=1;j<n;j++)x-=U(a[j])*f[n-j];f[n]=x;
            }
            int height=0;target_walk(1,a,v,f,height);
            if(height>maxDepth){maxDepth=height;longest=word;std::cerr<<"depth "<<height<<" "<<graphs<<"\n";}
        }
    }
    void graphs_rec(int pos,int used){
        if(pos==used*base){emit(used);return;}
        for(int dst=0;dst<used;dst++){T[pos]=dst;graphs_rec(pos+1,used);}
        if(used<states){T[pos]=used;graphs_rec(pos+1,used+1);}
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;int base=std::stoi(argv[1]),s=std::stoi(argv[2]),mode=std::stoi(argv[3]);
    if(base<2||base>12||s<1||s>10||mode<0||mode>1)return 2;
    Gate g;std::cerr<<"catalog "<<g.hashes[0].size()<<" "<<g.hashes[1].size()<<" "<<g.hashes[2].size()<<" low "
                   <<std::count(g.allowed.begin(),g.allowed.end(),1)<<"\n";
    Search t(g,base,s,mode);t.graphs_rec(0,1);
    std::cout<<base<<" "<<s<<" "<<mode<<" "<<t.graphs<<" "<<t.labels<<" "<<t.passes<<" "
             <<t.deep.size()<<" "<<t.visited<<" "<<t.maxDepth<<"\n"<<t.longest<<"\n";return 0;
}
