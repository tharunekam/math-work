#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

struct Matrix { int a,b,c,d; };
static Matrix turn(Matrix x){return {x.b,-x.a,x.d,-x.c};}
static Matrix shift(Matrix x,int sign){return {x.a,x.b+sign*x.a,x.c,x.d+sign*x.c};}
class Census {
    int radius,minN,minSplit,window;
    std::vector<std::vector<int>> divisors;
    std::vector<std::unordered_map<int,int>> hits;
    std::vector<std::int64_t> layers;
    int maximum=0;
    std::int64_t checks=0,physical=0;
    static int residue(int x,int n){int r=x%n;return r<0?r+n:r;}
    void add(Matrix x,int d){
        if(d>radius)return;
        ++layers[d];
        int c=std::abs(x.c);
        maximum=std::max(maximum,std::max(c,std::abs(x.d)));
        if(c>window)throw std::runtime_error("bottom-row window");
        if(c<minN-1)return;
        for(int n:divisors[c]){
            ++checks;
            int u=residue(-x.a,n),v=residue(x.d,n);
            int a=std::min(u,n-u),b=std::min(v,n-v);
            if(std::min(a,b)<minSplit||200*std::max(a,b)>93*n||std::abs(a-b)>1)continue;
            // Simultaneous central sign normalization leaves this relative sign unchanged.
            bool same=(u<=n/2)==(v<=n/2);
            int k=std::min(a,b),tag=(k*2+std::abs(b-a))*2+int(same);
            ++physical;
            auto it=hits[n].find(tag);
            if(it==hits[n].end())hits[n].emplace(tag,d);else it->second=std::min(it->second,d);
        }
    }
    void visit(Matrix a,int h,int s){
        if(h>=radius)return;
        Matrix b=shift(a,s),c=turn(b);
        add(b,h+1);add(c,h+2);visit(b,h+1,s);
        if(h+2>radius)return;
        Matrix x=shift(c,s),y=turn(x);
        add(y,h+2);add(x,h+3);visit(y,h+2,-s);
    }
public:
    Census(int r,int n,int m):radius(r),minN(n),minSplit(m),window(100000),
        divisors(window+1),hits(window+2),layers(r+1){
        if(r<3||r>38||n<3||m<1||2*m-1<=r)throw std::runtime_error("c=1 requires separate treatment");
        for(int n0=n;n0<=window+1;n0++)for(int gap=n0;gap<=window+1;gap+=n0){
            if(gap-1<=window)divisors[gap-1].push_back(n0);
            if(gap+1<=window)divisors[gap+1].push_back(n0);
        }
    }
    void run(){
        Matrix id{1,0,0,1};add(id,0);add(turn(id),1);visit(id,0,1);visit(id,0,-1);
        std::int64_t a=0,b=1,total=0;
        for(int i=0;i<=radius;i++)total+=layers[i];
        for(int i=0;i<radius+4;i++){auto t=a+b;a=b;b=t;}
        if(total!=2*a-6)throw std::runtime_error("incomplete integral half ball");
        std::cout<<"{\"radius\":"<<radius<<",\"minimumLevel\":"<<minN<<",\"minimumSplit\":"<<minSplit<<",\"height\":"<<maximum<<",\"projectiveBall\":"<<total<<",\"modulusTests\":"<<checks<<",\"physicalHits\":"<<physical<<",\"layers\":[";
        for(int i=0;i<=radius;i++){if(i)std::cout<<',';std::cout<<layers[i];}
        std::cout<<"],\"byLevel\":[";bool first=true;
        for(int n=minN;n<=maximum+1;n++){if(hits[n].empty())continue;if(!first)std::cout<<',';first=false;
            std::cout<<'['<<n<<",[";std::vector<std::pair<int,int>> sorted(hits[n].begin(),hits[n].end());std::sort(sorted.begin(),sorted.end());
            for(std::size_t i=0;i<sorted.size();i++){if(i)std::cout<<',';auto [key,d]=sorted[i];int k=key/4;
                std::cout<<'['<<k<<','<<k+(key/2)%2<<','<<(key%2)<<','<<d<<']';}
            std::cout<<"]]";
        }std::cout<<"]}\n";
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 64;
    Census c(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));c.run();
}
