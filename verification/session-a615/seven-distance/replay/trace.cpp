// Emit short certificates for the 174 starts. Input: t rows of two-sided
// table words. Output: depth-first proof trees, one opcode per line.
// Session sess-20261210-0059-a615.
#include <array>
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
int current=0,peak=0;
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
    int best=100000,S=-1,X=-1;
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
        int rank=forced?0:1000*pop(reduced)+10*pop(choices)-need;
        if(rank<best){
            S=s;X=x;best=rank;
            options=forced?bit(__builtin_ctzll(choices)):reduced;
        }
    }
    assert(S>=0);
    emit(best==0?1:2,S,X,options);
    while(options){
        int v=take(options);
        g[S][X]^=bit(v);g[1-S][v]^=bit(X);
        solve(g);
        g[S][X]^=bit(v);g[1-S][v]^=bit(X);
    }
}
int main(){
    int t;assert(scanf("%d",&t)==1);
    for(int i=0;i<t;i++){
        Rows g{};for(auto& r:g)for(auto& w:r)assert(scanf("%llx",&w)==1);
        current=0;
        printf("case %d\n",i);
        solve(g);
        peak=max(current,peak);
    }
    fprintf(stderr,"starts=%d states=%ld peak=%d hints=%ld/%ld dead=%ld forced=%ld fork=%ld clique=%ld\n",
        t,states,peak,hints,totalhints,kinds[0],kinds[1],kinds[2],kinds[3]);
}
