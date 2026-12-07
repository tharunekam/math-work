#include <array>
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int N = 2187;
constexpr int F = 3481;
int sumLow[81][81];
int negPoint[N];
int plusPoint(int x, int y) {
    return sumLow[x%81][y%81] + 81*sumLow[x/81][y/81];
}
struct Classes {
    std::vector<int> parent;
    std::vector<int> rank;
    int joins = 0;
    Classes(std::vector<int> old) : parent(std::move(old)), rank(F*N,0) {}
    int root(int x) {
        int r=x;
        while (parent[r]!=r) r=parent[r];
        while (parent[x]!=x) {int y=parent[x]; parent[x]=r; x=y;}
        return r;
    }
    void merge(int x,int y) {
        x=root(x);y=root(y);if(x==y)return;
        if(rank[x]<rank[y])std::swap(x,y);
        parent[y]=x;if(rank[y]==rank[x])++rank[x];
        ++joins;
    }
};
template <typename T> std::vector<T> read(const char *file, size_t n) {
    if(std::filesystem::file_size(file)!=n*sizeof(T))throw std::runtime_error("wrong byte length");
    std::vector<T> ans(n);std::ifstream s(file,std::ios::binary);
    s.read(reinterpret_cast<char*>(ans.data()),ans.size()*sizeof(T));
    if(!s)throw std::runtime_error("missing binary input");return ans;
}
int main(int argc,char **argv){
    if(argc!=6){std::cerr<<"usage: close FLAGS OLD_CLASSES SIGNS EQUALITIES OUT_FLAGS\n";return 2;}
    for(int x=0;x<81;x++)for(int y=0;y<81;y++){
        int u=x,v=y,z=0;for(int d=1;d<81;d*=3){z+=((u%3+v%3)%3)*d;u/=3;v/=3;}sumLow[x][y]=z;
    }
    for(int x=0;x<N;x++)negPoint[x]=plusPoint(x,x);
    auto flags=read<uint8_t>(argv[1],N*F);Classes group(read<int>(argv[2],N*F));
    std::vector<std::pair<int,int>> dirs;int d,t;
    std::ifstream sign(argv[3]);while(sign>>d>>t){dirs.emplace_back(d,t);dirs.emplace_back(negPoint[d],t);}
    std::ifstream edges(argv[4]);int a,b,r,edge=0;
    while(edges>>a>>b>>r){++edge;for(int x=0;x<N;x++)group.merge(a*N+x,b*N+plusPoint(x,r));}
    std::vector<uint8_t> handled(N*F,0);int wave=0;
    for(;;){
        std::vector<int> pos;for(int i=0;i<N*F;i++)if(flags[i]==1&&!handled[i]){pos.push_back(i);handled[i]=1;}
        for(int cell:pos){int p=cell%N,off=cell-p;
            for(auto [axis,total]:dirs){
                int q=plusPoint(p,axis),z=plusPoint(total,negPoint[plusPoint(p,q)]);
                if(z==p||z==q)throw std::runtime_error("degenerate signed point");
                group.merge(off+q,off+z);
            }
        }
        std::vector<uint8_t> labels(N*F,0);std::vector<int> source(N*F,-1);
        for(int i=0;i<N*F;i++)if(flags[i]){
            int j=group.root(i);if(labels[j]&&labels[j]!=flags[i]){std::cout<<"CONFLICT "<<source[j]<<" "<<i<<"\n";return 3;}
            labels[j]=flags[i];source[j]=i;
        }
        int plus=0,minus=0;for(int i=0;i<N*F;i++)if(!flags[i]){
            uint8_t n=labels[group.root(i)];if(n){flags[i]=n;plus+=(n==1);minus+=(n==2);}
        }
        std::cout<<"wave "<<wave++<<" inputs "<<pos.size()<<" equalities "<<edge<<" unions "<<group.joins<<" new_in "<<plus<<" new_out "<<minus<<"\n";
        if(!plus)break;
    }
    std::ofstream out(argv[5],std::ios::binary);out.write(reinterpret_cast<char*>(flags.data()),flags.size());
    return !out;
}
