#include <algorithm>
#include <cmath>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

static int shard=0,bits=4;
struct Matrix { int a,b,c,d; };
static Matrix turn(Matrix x){return {x.b,-x.a,x.d,-x.c};}
static Matrix shift(Matrix x,int sign){return {x.a,x.b+sign*x.a,x.c,x.d+sign*x.c};}
class Census {
    int radius,minN,minSplit,window;
    std::vector<std::vector<int>> divisors;
    std::vector<std::unordered_map<int,int>> hits;
    std::vector<std::int64_t> layers;
    struct Frame { int bound=0,z=0,x=0,e=0,h=0,sign=0,tail=0; };
    std::vector<Frame> certificates;std::int64_t removed=0;
    const Frame& frame(int n){
        auto& f=certificates[n];if(f.bound)return f;f.bound=93*n/200+1;
        for(int z=1;z<=12;z++)for(int x=-z;x<=z;x++){
            int64_t a=1+int64_t(n)*x,c=int64_t(n)*z,u=a,v=c,p=1,r=0,cost=0;
            while(v&&cost<f.bound){int64_t q=int64_t(std::floor(double(u)/v+0.5));
                cost+=std::abs(q)+1;auto w=u-q*v,s=p-q*r;u=-v;v=w;p=-r;r=s;}
            if(v||std::abs(u)!=1||cost>=f.bound)continue;
            int64_t d=u*p,b=(a*d-1)/c,raw=(b%n+n)%n;int e=std::min<int>(int(raw),n-int(raw));
            if(cost>e)continue;int bound=(e+int(cost)+1)/2;if(bound>=f.bound)continue;
            int sign=(raw==e?1:-1),tail=(sign*bound-int(raw))%n;
            if(2*tail>n)tail-=n;if(2*tail< -n)tail+=n;
            f={bound,z,x,e,int(cost),sign,tail};
        }
        return f;
    }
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
            if(std::max(a,b)>=frame(n).bound){++removed;continue;}
            auto it=hits[n].find(tag);
            if(it==hits[n].end())hits[n].emplace(tag,d);else it->second=std::min(it->second,d);
        }
    }
    void visit(Matrix a,int h,int s,int code,int depth){
        if(depth==bits&&code!=shard)return;bool emit=depth>=bits||shard==0;
        if(h>=radius)return;
        Matrix b=shift(a,s),c=turn(b);
        if(emit){add(b,h+1);add(c,h+2);}visit(b,h+1,s,depth<bits?2*code:code,depth+1);
        if(h+2>radius)return;
        Matrix x=shift(c,s),y=turn(x);
        if(emit){add(y,h+2);add(x,h+3);}visit(y,h+2,-s,depth<bits?2*code+1:code,depth+1);
    }
public:
    Census(int r,int n,int m):radius(r),minN(n),minSplit(m),window(r<=42?300000:r<=44?550000:1000000),
        divisors(window+1),hits(window+2),layers(r+1),certificates(window+2){
        if(r<3||r>45||n<3||m<1||2*m-1<=r)throw std::runtime_error("c=1 requires separate treatment");
        for(int n0=n;n0<=window+1;n0+=2)for(int gap=n0;gap<=window+1;gap+=n0){
            if(gap-1<=window)divisors[gap-1].push_back(n0);
            if(gap+1<=window)divisors[gap+1].push_back(n0);
        }
    }
    void run(){
        Matrix id{1,0,0,1};if(shard==0){add(id,0);add(turn(id),1);}visit(id,0,1,0,1);visit(id,0,-1,1,1);
        std::int64_t a=0,b=1,total=0;
        for(int i=0;i<=radius;i++)total+=layers[i];
        for(int i=0;i<radius+4;i++){auto t=a+b;a=b;b=t;}
        if(total<=0||total>2*a-6)throw std::runtime_error("incomplete integral half ball");
        std::cout<<"{\"radius\":"<<radius<<",\"minimumLevel\":"<<minN<<",\"minimumSplit\":"<<minSplit<<",\"height\":"<<maximum<<",\"projectiveBall\":"<<total<<",\"modulusTests\":"<<checks<<",\"physicalHits\":"<<physical<<",\"layers\":[";
        for(int i=0;i<=radius;i++){if(i)std::cout<<',';std::cout<<layers[i];}
        std::cout<<"],\"byLevel\":[";bool first=true;
        for(int n=minN;n<=maximum+1;n++){if(hits[n].empty())continue;if(!first)std::cout<<',';first=false;
            std::cout<<'['<<n<<",[";std::vector<std::pair<int,int>> sorted(hits[n].begin(),hits[n].end());std::sort(sorted.begin(),sorted.end());
            for(std::size_t i=0;i<sorted.size();i++){if(i)std::cout<<',';auto [key,d]=sorted[i];int k=key/4;
                std::cout<<'['<<k<<','<<k+(key/2)%2<<','<<(key%2)<<','<<d<<']';}
            std::cout<<"]]";
        }std::cout<<"],\"framePruned\":"<<removed<<",\"frames\":[";first=true;
        for(int n=minN;n<=maximum+1;n+=2){const auto& f=certificates[n];if(!f.z)continue;if(!first)std::cout<<',';first=false;
            std::cout<<'['<<n<<','<<f.bound<<','<<f.z<<','<<f.x<<','<<f.e<<','<<f.h<<','<<f.sign<<','<<f.tail<<']';}
        std::cout<<"]}\n";
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 64;shard=std::atoi(argv[4]);bits=std::atoi(argv[5]);if(bits<1||bits>12||shard<0||shard>=(1<<bits))return 64;
    Census c(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));c.run();
}
