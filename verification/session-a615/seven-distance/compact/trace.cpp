// Emit short certificates for the 174 starts. Input: t rows of two-sided
// table words. Output: depth-first proof trees, one opcode per line.
// Session sess-20261210-0059-a615.
#include <array>
#include <cstdlib>
#include <vector>
#include <cstdio>
#include <cassert>
#include <cstdint>
#include <algorithm>
using namespace std;
using W = unsigned long long;
using Row = array<W,35>;
using Rows = array<Row,2>;
int pop(W x){return __builtin_popcountll(x);}
int take(W& x){assert(x);int i=__builtin_ctzll(x);x&=x-1;return i;}
W bit(int j){return 1ULL<<j;}
W hop(W x,const Row &r){W a=0;while(x)a|=r[take(x)];return a;}
struct Hint{int s,x,y;};
long states=0,kinds[4]={},hints=0,totalhints=0;
int current=0,peak=0; int R1=0,R2=0,R3=0,R4=0,R5=0,R6=0,R7=0;
void finish(const Rows& g){
    for(int s:{0,1}){
        Row far{};
        for(int i=0;i<35;i++){
            W mask=bit(i);
            for(int k=0;k<2;k++)mask|=hop(hop(mask,g[s]),g[1-s]);
            far[i]=((1ULL<<35)-1)&~mask;
        }
        for(int i=0;i<35;i++){
            W five=far[i]|bit(i);
            if(pop(five)!=5)continue;
            bool good=true;
            for(W others=far[i];others;){
                int j=take(others);
                if((far[j]|bit(j))!=five)good=false;
            }
            if(good){printf("3 %d %llu\n",s,five);kinds[3]++;return;}
        }
    }
    assert(false);
}
void solve(Rows& g){
    ++states;++current;
    W room[2]={};
    for(int s:{0,1})for(int i=0;i<35;i++)
        if(pop(g[s][i])<3)room[s]|=bit(i);
    if(!room[0]&&!room[1]){finish(g);return;}
    Rows avail{},compat{};
    for(int s:{0,1})for(W vs=room[s];vs;){
        int x=take(vs);
        W u=bit(x);
        for(int t=0;t<3;t++)u|=hop(hop(u,g[s]),g[1-s]);
        compat[s][x]=room[s]&~u;
        avail[s][x]=room[1-s]&~hop(u,g[s]);
    }
    Rows base=avail;
    vector<Hint> trail;
    auto drop=[&](Rows& a,Hint h){
        auto [s,x,y]=h;
        if(pop(a[s][x]&compat[1-s][y])+pop(g[s][x])<2){
            a[s][x]&=~bit(y);
            a[1-s][y]&=~bit(x);
        }
    };
    auto emit=[&](int kind,int s,int x,W options){
        int need=3-pop(g[s][x]);
        auto good=[&](const Rows& a){
            W left=a[s][x];
            if(kind==0)return pop(left)<need;
            if(kind==1)return pop(left)==need && (left&options);
            return !(left&~avail[s][x]);
        };
        vector<Hint> keep;
        if(!good(base)){
            vector<Rows> prefix{base};
            for(auto h:trail){
                prefix.push_back(prefix.back());
                drop(prefix.back(),h);
            }
            assert(good(prefix.back()));
            for(int i=int(trail.size())-1;i>=0;i--){
                Rows r=prefix[i];
                for(auto it=keep.rbegin();it!=keep.rend();++it)drop(r,*it);
                if(!good(r))keep.push_back(trail[i]);
            }
            reverse(keep.begin(),keep.end());
            for(auto h:keep)drop(base,h);
            assert(good(base));
        }
        hints+=keep.size();totalhints+=trail.size();kinds[kind]++;
        printf("%d %d %zu",kind,35*s+x,keep.size());
        for(auto [t,u,v]:keep)printf(" %d",1225*t+35*u+v);
        for(W w=options;w;){
            int y=take(w),sibling=y;
            for(W z=avail[s][x]&~options;z;){
                int v=take(z);
                if(g[1-s][y]==g[1-s][v]){
                    assert(sibling==y);sibling=v;
                }
            }
            printf(" %d",35*y+sibling);
        }
        puts("");
    };
    for(int s:{0,1})for(W vs=room[s];vs;){
        int x=take(vs);
        if(pop(avail[s][x])+pop(g[s][x])<3){emit(0,s,x,0);return;}
    }
    for(;;){
        bool changed=false;
        for(int s:{0,1})for(W vs=room[s];vs;){
            int x=take(vs),n=3-pop(g[s][x]);
            if(pop(avail[s][x])<n){emit(0,s,x,0);return;}
            if(n<2)continue;
            for(W ys=avail[s][x];ys;){
                int y=take(ys);
                if(pop(avail[s][x]&compat[1-s][y])<n-1){
                    changed=true;
                    avail[s][x]&=~bit(y);avail[1-s][y]&=~bit(x);
                    trail.push_back({s,x,y});
                }
            }
        }
        if(!changed)break;
    }
    int best=1000000000,S=-1,X=-1;bool forcedChoice=false;
    W options=0;
    for(int s:{0,1})for(W vs=room[s];vs;){
        int x=take(vs),need=3-pop(g[s][x]);
        W choices=avail[s][x];
        assert(pop(choices)>=need);
        W reduced=choices;
        for(W w=choices;w;){
            int y=take(w);
            if(!(reduced&bit(y)))continue;
            for(W z=w;z;){int v=take(z);if(g[1-s][y]==g[1-s][v])reduced&=~bit(v);}
        }
        bool forced=pop(choices)==need;
        int cost=pop(base[s][x])-pop(choices);
        int minfree=100,sumneed=0;
        for(W w=reduced;w;){
            int v=take(w);
            sumneed+=3-pop(g[1-s][v]);
            minfree=min(minfree,pop(avail[1-s][v]));
        }
        int rank=forced?R1*cost+R2*need:100000+1000*pop(reduced)+R3*cost+R4*need+R5*pop(choices)+R6*minfree+R7*sumneed;

        if(rank<best){
            S=s;X=x;best=rank;forcedChoice=forced;
            options=forced?bit(__builtin_ctzll(choices)):reduced;
        }
    }
    assert(S>=0);
    emit(forcedChoice?1:2,S,X,options);
    while(options){
        int v=take(options);
        g[S][X]^=bit(v);g[1-S][v]^=bit(X);
        solve(g);
        g[S][X]^=bit(v);g[1-S][v]^=bit(X);
    }
}
// Rank profiles selected independently by the packed proof size.
// No pruning depends on this ordering. The checker validates the tree.
constexpr int profiles[][7]={
    {0,1,-5,1,10,-20,20},
    {0,1,15,0,50,20,-20},
    {100,1,-5,1,-50,-20,-20},
    {100,1,-5,150,0,-20,20},
    {100,0,0,-150,0,-20,0},
    {100,0,0,-1,10,0,0},
    {0,0,0,-1,10,0,0},
    {100,0,1,0,0,0,0},
    {0,0,-5,-150,-50,1,-20},
    {100,-1,200,150,-50,-20,20},
    {100,0,200,1,10,-1,-20},
    {100,-1,0,150,0,-1,20},
    {100,-1,0,1,10,20,20},
    {100,1,15,1,50,-20,20},
    {100,0,0,150,10,1,20},
    {-100,1,0,1,0,20,0},
    {100,1,0,150,-50,-1,20},
    {100,0,0,0,10,20,20},
    {0,0,0,0,50,-20,-20},
    {100,1,15,0,-50,-1,0},
    {100,0,200,1,10,20,-20},
    {100,0,15,150,50,20,0},
    {-100,1,0,150,0,1,20},
    {-100,1,200,-150,-50,1,-20},
    {100,0,-5,-150,50,1,-20},
    {-100,0,0,0,0,1,0},
    {100,-1,0,0,50,20,20},
    {0,-1,0,1,0,1,-20},
    {-100,0,200,0,0,1,0}
};
constexpr int chosen[174]={
    0,1,2,3,2,1,1,4,5,6,7,8,1,6,6,6,9,6,5,10,6,6,6,6,8,1,5,6,6,11,6,5,6,8,8,6,6,5,12,6,11,6,5,6,13,14,14,0,15,16,17,1,13,17,10,18,18,19,20,9,1,20,7,5,21,14,14,14,3,9,22,23,6,6,18,5,6,12,7,19,7,6,6,24,12,6,6,24,14,6,25,4,26,8,25,5,5,6,6,6,6,25,6,11,6,10,6,19,7,6,8,9,9,6,6,6,19,6,6,6,8,6,2,6,10,6,5,7,7,6,7,5,9,12,6,6,6,6,6,7,6,11,6,6,6,6,11,6,6,7,11,27,6,18,11,7,7,2,5,5,5,6,8,6,12,25,11,7,28,6,8,23,6,7
};
int main(){
    int t;assert(scanf("%d",&t)==1&&t==174);
    for(int i=0;i<t;i++){
        auto p=profiles[chosen[i]];
        R1=p[0];R2=p[1];R3=p[2];R4=p[3];R5=p[4];R6=p[5];R7=p[6];
        Rows g{};for(auto& r:g)for(auto& w:r)assert(scanf("%llx",&w)==1);
        current=0;
        printf("case %d\n",i);
        solve(g);
        peak=max(current,peak);
    }
    fprintf(stderr,"starts=%d states=%ld peak=%d hints=%ld/%ld dead=%ld forced=%ld fork=%ld clique=%ld\n",
        t,states,peak,hints,totalhints,kinds[0],kinds[1],kinds[2],kinds[3]);
}
