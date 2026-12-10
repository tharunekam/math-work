// Session sess-20261210-0059-a615. Standalone numerical search for the four
// seven-rung seeds. This experiment emits no trusted mathematical assertion.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using W = uint64_t;
using Rows = std::array<W,70>;
constexpr W all = (W(1) << 35) - 1;
constexpr W bit(int i) {return W(1) << (i%35);}
constexpr int same(int x) {return x<35 ? 0 : 35;}
constexpr int opp(int x) {return 35 - same(x);}
int count(W x) {return __builtin_popcountll(x);}
int first(W x) {assert(x);return __builtin_ctzll(x);}
int take(W& x) {int i=first(x);x&=x-1;return i;}
W hop(const Rows& a, int off, W set) {
    W ans=0;
    while(set)ans |= a[off+take(set)];
    return ans;
}
void set(Rows& a, int x, int y) {a[x]|=bit(y);a[y]|=bit(x);}
void clear(Rows& a, int x, int y) {a[x]&=~bit(y);a[y]&=~bit(x);}
struct Graph {
    Rows adj{};
    int used[2]{};
};
Rows rail{};
int path[7][5]{};
Graph seed(bool l,bool r) {
    Graph g;
    rail={};
    for(int i=0;i<6;i++)for(int p=0;p<5;p++)
        path[i][p]=35*((i+p)%2)+(5*i+p)/2;
    path[6][0]=15;path[6][4]=16;
    path[6][1]=l?36:50;path[6][3]=r?35:(l?50:51);
    path[6][2]=(l||r)?1:17;
    g.used[0]=(l||r)?17:18;g.used[1]=15+(!l)+(!r);
    for(int i=0;i<7;i++){
        for(int p=0;p<4;p++)set(g.adj,path[i][p],path[i][p+1]);
        for(int p:{0,4}){
            if(i)set(g.adj,path[i][p],path[i-1][p]);
            if(i>=2)set(rail,path[i][p],path[i-2][4-p]);
        }
    }
    return g;
}
W reach(const Rows& a,int x,int k){
    W ans=bit(x);int off=same(x);
    for(int i=0;i<k;i++){ans=hop(a,off,ans);off=35-off;}
    return ans;
}
#include <vector>
#include <fstream>
#include <string>
struct Hint {
    int op,x,y,z;
    int code()const{return 85750*op+42875*(x/35)+1225*(x%35)+35*(y%35)+z%35;}
};
struct Bounds {
    Rows G{},A{},U{},P{},ban{},cut{};
    std::vector<Hint> work;
    Hint dead{};
    bool reject(int op,int x,int z=0){dead={op,x,0,z};return false;}
    void refresh(){
        W room[2]={all,all};
        for(int x=0;x<70;x++)if(count(G[x])>=3)room[x/35]&=~bit(x);
        for(int x=0;x<70;x++){
            P[x]=all&~(bit(x)|cut[x]|reach(G,x,4));
            U[x]=G[x]|((count(G[x])<3)?room[1-x/35]&~(reach(G,x,7)|ban[x]):0);
        }
    }
    bool propagate(const Graph& g) {
        G=g.adj;A=rail;
        refresh();
        for(int round=0;round<12;round++){
            auto length=work.size();
            for(int x=0;x<70;x++){
                if(count(G[x])>3)return reject(0,x);
                if(count(U[x])<3)return reject(1,x);
            }
            for(int x=0;x<70;x++){
                W adds=all&~(bit(x)|reach(U,x,4)|A[x]);
                while(adds){
                    int y=same(x)+take(adds);
                    work.push_back({0,x,y,0});set(A,x,y);
                }
            }
            for(int x=0;x<70;x++){
                if((A[x]&~P[x]))return reject(4,x);
                if(count(A[x])>4)return reject(2,x);
                if(count(P[x])<4)return reject(3,x);
                if(count(P[x])==4)
                    for(W add=P[x]&~A[x];add;){
                        int y=same(x)+take(add);
                        work.push_back({1,x,y,0});set(A,x,y);
                    }
                if(count(A[x])==4)
                    for(W c=P[x]&~A[x];c;){
                        int y=same(x)+take(c);
                        work.push_back({2,x,y,0});clear(P,x,y);set(cut,x,y);
                    }
                W M=0;
                for(W ys=A[x];ys;){
                    W row=G[same(x)+take(ys)];
                    if(M&row)return reject(5,x,opp(x)+first(M&row));
                    M|=row;
                }
                W L=hop(P,opp(x),U[x]);
                if(M&~L)return reject(6,x,opp(x)+first(M&~L));
                W free=L&~M;
                for(W ys=P[x]&~A[x];ys;){
                    int y=same(x)+take(ys);
                    if(G[y]&~free){
                        int z=opp(x)+first(G[y]&~free);
                        work.push_back({3,x,y,z});clear(P,x,y);set(cut,x,y);
                    }
                }
                for(W ys=A[x];ys;){
                    int y=same(x)+take(ys);
                    for(W c=U[y]&~G[y]&~free;c;){
                        int z=opp(x)+take(c);
                        work.push_back({4,x,y,z});clear(U,y,z);set(ban,y,z);
                    }
                }
                for(W zs=M;zs;){
                    int z=opp(x)+take(zs);
                    W witness=U[x]&P[z];
                    if(!witness)return reject(6,x,z);
                    if(count(witness)==1){
                        int b=opp(x)+first(witness);
                        if(!(G[x]&bit(b))||!(A[z]&bit(b))){
                            work.push_back({5,x,b,z});
                            set(A,z,b);
                            if(!(G[x]&bit(b))){set(G,x,b);refresh();}
                        }
                    }
                }
            }
            if(work.size()==length)break;
        }
        for(int x=0;x<70;x++)if(count(U[x])<3)return reject(1,x);
        return true;
    }
};
void step(Bounds& b, Hint h){
    int x=h.x,y=h.y,z=h.z;
    auto low=[&](){return b.A[x]&b.G[z];};
    auto high=[&](){return b.U[x]&b.P[z];};
    auto blocked=[&](){return !high()||(low()&~bit(y));};
    switch(h.op){
        case 0: {
            if(x==y)break;
            W a=b.U[x],d=b.U[y];
            bool ok=true;
            for(int i=same(x);i<same(x)+35;i++)
                if((a&b.U[i])&&(d&b.U[i])){ok=false;break;}
            if(ok)set(b.A,x,y);
            break;
        }
        case 1: if(count(b.P[x])<=4 && (b.P[x]&bit(y)))set(b.A,x,y);break;
        case 2:
            if(count(b.A[x])>=4 && !(b.A[x]&bit(y))){clear(b.P,x,y);set(b.cut,x,y);}
            break;
        case 3:
            if((b.G[y]&bit(z))&&blocked()){clear(b.P,x,y);set(b.cut,x,y);}
            break;
        case 4:
            if((b.A[x]&bit(y))&&blocked()){
                if(!(b.G[y]&bit(z)))clear(b.U,y,z);
                set(b.ban,y,z);
            }
            break;
        case 5:
            if(low() && !(high()&~bit(y))){
                set(b.A,z,y);
                if(!(b.G[x]&bit(y))){set(b.G,x,y);b.refresh();}
            }
            break;
        default:std::abort();
    }
}
bool dead(const Bounds& b,Hint h){
    int x=h.x,z=h.z;
    switch(h.op){
        case 0:return count(b.G[x])>3;
        case 1:return count(b.U[x])<3;
        case 2:return count(b.A[x])>4;
        case 3:return count(b.P[x])<4;
        case 4:return b.A[x]&~b.P[x];
        case 5:return count(b.A[x]&b.G[z])>1;
        case 6:return (b.A[x]&b.G[z]) && !(b.U[x]&b.P[z]);
        default:std::abort();
    }
}
void trim(const Graph& g,Bounds& b,int x,W choices,int fresh){
    auto accepted=[&](const Bounds& q){
        if(x<0)return dead(q,b.dead);
        W cover=choices;
        if(fresh<35 && (choices&bit(fresh)))cover|=all&~((W(1)<<fresh)-1);
        return !(q.U[x]&~g.adj[x]&~cover);
    };
    Bounds init;init.G=g.adj;init.A=rail;init.refresh();
    if(accepted(init)){b.work.clear();return;}
    std::vector<Bounds> prefix;
    prefix.reserve(b.work.size()+1);
    prefix.push_back(init);
    for(auto a:b.work){prefix.push_back(prefix.back());step(prefix.back(),a);}
    assert(accepted(prefix.back()));
    std::vector<Hint> keep;
    for(int j=(int)b.work.size()-1;j>=0;--j){
        Bounds q=prefix[j];
        for(auto it=keep.rbegin();it!=keep.rend();it++)step(q,*it);
        if(!accepted(q))keep.push_back(b.work[j]);
    }
    std::reverse(keep.begin(),keep.end());
    for(auto a:keep)step(init,a);
    assert(accepted(init));b.work=keep;
}
long long actions[6]{},terminal[7]{};
std::ofstream trace;
int biggest=0;
void emit(const Graph& g, Bounds& b,int x=-1,W choices=0,int fresh=0){
    trim(g,b,x,choices,fresh);
    if(x<0)terminal[b.dead.op]++;
    biggest=std::max(biggest,(int)b.work.size());
    if(trace)trace<<x<<' '<<fresh<<' '<<choices<<' '<<b.dead.code();
    for(auto a:b.work){
        actions[a.op]++;
        if(trace)trace<<' '<<a.code();
    }
    if(trace)trace<<'\n';
}
int states=0,leaves=0,maxDepth=0;
void search(const Graph& g,int depth){
    states++;maxDepth=std::max(maxDepth,depth);
    Bounds b;
    if(!b.propagate(g)){emit(g,b);leaves++;return;}
    W best=0;int pick=-1,score=1000000;
    for(int t=0;t<2;t++)for(int i=0;i<g.used[t];i++){
        int x=35*t+i,left=3-count(g.adj[x]);
        if(!left)continue;
        W choices=b.U[x]&~g.adj[x];
        assert(count(choices)>=left);
        W known=(W(1)<<g.used[1-t])-1,fresh=choices&~known;
        W distinct=(choices&known)|(fresh?bit(first(fresh)):0);
        int rank=20*left+count(choices);
        if(count(choices)!=left)
            rank=100000+1000*count(distinct)+200*left+10*count(choices)
                -1000*count(rail[x])-1500*count(b.A[x]);
        if(rank<score){score=rank;pick=x;best=distinct;}
    }
    if(pick<0||best==0){std::fprintf(stderr,"unclosed branch\n");std::exit(1);}
    emit(g,b,pick,best,g.used[opp(pick)/35]);
    while(best){
        Graph child=g;int y=opp(pick)+take(best);
        if(y%35>=g.used[y/35]){
            assert(y%35==g.used[y/35]);child.used[y/35]++;
        }
        set(child.adj,pick,y);
        search(child,depth+1);
    }
}
int main(int argc,char**argv){
    for(bool l:{true,false})for(bool r:{true,false}){
        if(argc>1)trace.open(std::string(argv[1])+"-"+std::to_string(l)+std::to_string(r)+".txt");
        states=leaves=maxDepth=0;
        for(auto& a:actions)a=0;
        for(auto& a:terminal)a=0;
        biggest=0;
        search(seed(l,r),0);
        std::printf("left %d right %d states %d leaves %d depth %d\n",l,r,states,leaves,maxDepth);
        if(trace)trace.close();
        std::printf("max %d, action counts",biggest);for(auto a:actions)std::printf(" %lld",a);
        std::printf(", terminal");for(auto a:terminal)std::printf(" %lld",a);std::puts("");
    }
}
