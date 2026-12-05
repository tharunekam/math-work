#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <unordered_set>

constexpr int lim=64;
struct Shape {std::array<int,lim> p{},q{},rot{};};
struct Layout {std::array<int,lim> x{},y{};int W=0,H=0;double score=0;};
int n,S;std::array<int,lim> labels{};
Layout place(const Shape& z) {
    Layout r;std::array<int,lim> rank{};
    for(int i=0;i<n;++i)rank[z.q[i]]=i;
    double spill=0;
    for(int b=0;b<n;++b) {
        int j=z.p[b],x=0,y=0,w=labels[j]+z.rot[j],h=labels[j]+1-z.rot[j];
        for(int a=0;a<b;++a) {
            int i=z.p[a];
            if(rank[i]<rank[j])x=std::max(x,r.x[i]+labels[i]+z.rot[i]);
            else y=std::max(y,r.y[i]+labels[i]+1-z.rot[i]);
        }
        r.x[j]=x;r.y[j]=y;r.W=std::max(r.W,x+w);r.H=std::max(r.H,y+h);
        int inside=std::max(0,std::min(w,S-x))*std::max(0,std::min(h,S-y));
        spill+=w*h-inside;
    }
    int ox=std::max(0,r.W-S),oy=std::max(0,r.H-S);
    r.score=ox+oy+0.14*spill/S+0.04*std::abs(r.W-r.H)+0.003*(double(r.W)*r.H-S*S)/S;
    return r;
}
using Bits=std::uint64_t;
struct Bound { Bits mask; int capacity; bool vertical; };
bool choose_orientations(std::vector<Bound>& cs,Bits one,Bits zero,Bits guide,Bits& answer) {
    while(true) {
        Bits addOne=0,addZero=0;
        for(auto c:cs) {
            int used=__builtin_popcountll(c.mask&(c.vertical?zero:one));
            if(used>c.capacity)return false;
            if(used==c.capacity) {
                auto open=c.mask&~(one|zero);
                if(c.vertical)addOne|=open;else addZero|=open;
            }
        }
        if(addOne&addZero)return false;
        if(!(addOne|addZero))break;
        one|=addOne;zero|=addZero;
    }
    std::array<int,lim> votes{};int which=-1;
    for(auto c:cs) {
        Bits free=c.mask&~(one|zero);
        int allowed=c.capacity-__builtin_popcountll(c.mask&(c.vertical?zero:one));
        if(__builtin_popcountll(free)<=allowed)continue;
        for(Bits m=free;m;m&=m-1) {
            int i=__builtin_ctzll(m);votes[i]+=12/(allowed+1)+1;
            if(which<0 || votes[i]>votes[which])which=i;
        }
    }
    if(which<0){answer=one|(guide&~(one|zero));return true;}
    Bits bit=1ULL<<which;
    if(guide&bit)
        return choose_orientations(cs,one|bit,zero,guide,answer)||choose_orientations(cs,one,zero|bit,guide,answer);
    return choose_orientations(cs,one,zero|bit,guide,answer)||choose_orientations(cs,one|bit,zero,guide,answer);
}
bool orient_exact(Shape& z,int bound) {
    std::array<int,lim> rank{};for(int i=0;i<n;++i)rank[z.q[i]]=i;
    std::vector<Bound> constraints;
    for(int v=0;v<2;++v) {
        std::array<Bits,lim> next{};std::array<int,lim> maxLong{},maxShort{};
        for(int i=n-1;i>=0;--i) {
            int j=z.p[i],a=0,b=0;
            for(int l=i+1;l<n;++l) if((rank[j]>rank[z.p[l]])==bool(v)) {
                next[i]|=1ULL<<l;a=std::max(a,maxLong[l]);b=std::max(b,maxShort[l]);
            }
            maxLong[i]=a+labels[j]+1;maxShort[i]=b+labels[j];
            if(maxShort[i]>bound)return false;
        }
        auto dfs=[&](auto& self,int pos,Bits mask,int weight,int count)->void {
            int j=z.p[pos];mask|=1ULL<<j;weight+=labels[j];++count;
            bool extended=false;
            for(Bits m=next[pos];m;m&=m-1) {
                int child=__builtin_ctzll(m);
                if(weight+count+maxLong[child]<=bound)continue;
                extended=true;self(self,child,mask,weight,count);
            }
            if(!extended && weight+count>bound)constraints.push_back({mask,bound-weight,bool(v)});
        };
        for(int i=0;i<n;++i)if(maxLong[i]>bound)dfs(dfs,i,0,0,0);
    }
    Bits guide=0,answer=0;
    for(int i=0;i<n;++i)if(z.rot[i])guide|=1ULL<<i;
    if(!choose_orientations(constraints,0,0,guide,answer))return false;
    for(int i=0;i<n;++i)z.rot[i]=bool(answer&(1ULL<<i));
    return true;
}
int main(int argc,char**argv) {
    if(argc<7)return 2;
    S=std::atoi(argv[1]);int cycles=std::atoi(argv[2]),steps=std::atoi(argv[3]);
    std::mt19937_64 rng(std::strtoull(argv[4],nullptr,10));n=argc-5;
    if(n>lim || S<1 || cycles<1 || steps<1)return 2;
    int area=0;for(int i=0;i<n;++i){labels[i]=std::atoi(argv[i+5]);area+=labels[i]*(labels[i]+1);}
    if(area!=S*S)return 2;
    auto uniform=[&](){return std::generate_canonical<double,32>(rng);};
    Shape best;Layout br;br.score=1e99;
    long long total=0,examined=0;
    std::unordered_set<std::uint64_t> previously;
    for(int restart=0;restart<cycles;++restart) {
        Shape z;
        if (restart%5 && br.score<1e98) z=best;
        else {
            for(int i=0;i<n;++i){z.p[i]=z.q[i]=i;z.rot[i]=rng()%2;}
            std::shuffle(z.p.begin(),z.p.begin()+n,rng);std::shuffle(z.q.begin(),z.q.begin()+n,rng);
        }
        auto r=place(z);
        double start=(restart%5==0?0.16:0.035)*S*(0.65+uniform()*0.7);
        double temp=start,decay=std::pow(0.025/start,1.0/steps);
        for(int t=0;t<steps;++t,++total,temp*=decay) {
            Shape w=z;int mode=rng()%12,a=rng()%n,b;
            if(rng()%3) b=(a+1+rng()%std::min(6,n-1))%n;else b=rng()%n;
            if(mode<2)w.rot[a]^=1;
            else if(mode<5)std::swap(w.p[a],w.p[b]);
            else if(mode<8)std::swap(w.q[a],w.q[b]);
            else if(mode==8) {
                int j=w.p[a],k=w.p[b];
                std::swap(w.p[a],w.p[b]);
                for(int i=0;i<n;++i){if(w.q[i]==j)w.q[i]=k;else if(w.q[i]==k)w.q[i]=j;}
            } else {
                auto& seq=mode==9?w.p:w.q;
                if(a<b) std::rotate(seq.begin()+a,seq.begin()+a+1,seq.begin()+b+1);
                if(b<a) std::rotate(seq.begin()+b,seq.begin()+a,seq.begin()+a+1);
            }
            auto q=place(w);
            if(mode>=2 && q.W+q.H<=2*S+12 && std::max(q.W,q.H)<=S+8) {
                std::uint64_t hash=1469598103934665603ULL;
                for(int i=0;i<n;++i){hash=(hash^unsigned(w.p[i]+1))*1099511628211ULL;hash=(hash^unsigned(w.q[i]+1))*1099511628211ULL;}
                if(previously.size()>220000)previously.clear();
                if(previously.insert(hash).second) {
                    ++examined;
                    if(orient_exact(w,S))q=place(w);
                    else if(q.W>S+1 || q.H>S+1) {
                        if(orient_exact(w,S+1))q=place(w);
                    }
                }
            }
            if(q.score<br.score){best=w;br=q;}
            if(q.W<=S && q.H<=S) {
                std::cout<<"WITNESS "<<total+1<<"\n";
                for(int i=0;i<n;++i)std::cout<<labels[i]<<" "<<q.x[i]<<" "<<q.y[i]<<" "<<labels[i]+w.rot[i]<<" "<<labels[i]+1-w.rot[i]<<"\n";
                return 0;
            }
            if(q.score<=r.score || uniform()<std::exp((r.score-q.score)/temp)){z=w;r=q;}
        }
    }
    std::cout<<"UNKNOWN "<<total<<" "<<br.W<<" "<<br.H<<" "<<br.score<<" "<<examined<<"\n";
    for(int i=0;i<n;++i)std::cout<<labels[i]<<" "<<br.x[i]<<" "<<br.y[i]<<" "<<labels[i]+best.rot[i]<<" "<<labels[i]+1-best.rot[i]<<"\n";
}
