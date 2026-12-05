// Point-by-point exact cover of uncovered neighbors under prescribed section capacities.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <random>
#include <vector>
using Mask=unsigned __int128;
using Row=std::array<int,6>;
int group(int p){return p<=12?0:(p<=25?1:2);}
Mask bit(int p){return Mask(1)<<p;}
int first(Mask x){unsigned long long a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((unsigned long long)(x>>64));}
int count(Mask x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
struct Candidate{Mask mask;int type;};
struct Trial{
    std::array<Mask,66> neighbors;
    std::array<std::array<int,3>,66> caps{};
    int origin,limit,nodes=0;
    std::vector<Candidate> pool;
    std::array<std::vector<int>,66> lookup;
    std::vector<int> chosen;
    Trial(const std::vector<Row>&rows){
        for(int p=0;p<66;++p)neighbors[p]=((Mask(1)<<66)-1)^bit(p);
        int deg[66]{},xc[66]{},yc[66]{};
        for(const auto &r:rows){
            int a=0,b=0; Mask block=0;
            for(int p:r){a+=group(p)==0;b+=group(p)==1;block|=bit(p);}
            assert((a==0||a==1||a==3)&&(b==0||b==1||b==3)&&!(a==3&&b==3));
            for(int p:r){
                assert((neighbors[p]&(block^bit(p)))==(block^bit(p)));
                neighbors[p]&=~block;
                ++deg[p];xc[p]+=a-(group(p)==0);yc[p]+=b-(group(p)==1);
            }
        }
        for(int p=0;p<66;++p){
            int needed=13-deg[p];
            int x=group(p)==0?needed:13-xc[p],y=group(p)==1?needed:13-yc[p];
            caps[p]={needed-y,needed-x,x+y-needed}; // type X-only, Y-only, both
        }
    }
    void cliques(Mask rem,Mask partial,int left,int nx,int ny){
        if(!left){
            if(nx==0&&ny==0)return;
            int type=nx&&ny?2:(nx?0:1);
            if(caps[origin][type]<=0)return;
            for(Mask z=partial;z;z&=(z-1))if(caps[first(z)][type]<=0)return;
            int id=pool.size();pool.push_back({partial,type});
            for(Mask z=partial;z;z&=(z-1))lookup[first(z)].push_back(id);
            return;
        }
        while(count(rem)>=left){
            int p=first(rem);rem&=rem-1;
            int x=nx+(group(p)==0),y=ny+(group(p)==1);
            if(x>1||y>1)continue;
            cliques(rem&neighbors[p],partial|bit(p),left-1,x,y);
        }
    }
    bool cover(Mask todo,std::array<int,3> need){
        if(!todo)return true;
        if(++nodes>limit)return false;
        int best=-1,bsize=10000000;
        for(Mask z=todo;z;z&=z-1){
            int p=first(z),n=0;
            for(int id:lookup[p]){
                const auto &c=pool[id];
                if(need[c.type]&&(c.mask&todo)==c.mask && ++n>=bsize)break;
            }
            if(!n)return false;
            if(n<bsize){best=p;bsize=n;}
        }
        for(int id:lookup[best]){
            const auto &c=pool[id];
            if(need[c.type]<=0||(c.mask&todo)!=c.mask)continue;
            auto next=need;--next[c.type];chosen.push_back(id);
            if(cover(todo^c.mask,next))return true;
            chosen.pop_back();if(nodes>limit)return false;
        }
        return false;
    }
    int run(int p,int bound, unsigned seed=0){
        origin=p;limit=bound;nodes=0;pool.clear();for(auto &v:lookup)v.clear();chosen.clear();
        if(*std::min_element(caps[p].begin(),caps[p].end())<0)return 0;
        cliques(neighbors[p],0,5,group(p)==0,group(p)==1);
        if(seed){std::mt19937 gen(seed);for(auto &v:lookup)std::shuffle(v.begin(),v.end(),gen);}
        bool ok=cover(neighbors[p],caps[p]);
        return ok?1:(nodes>limit?-1:0);
    }
};
int main(int argc,char**argv){
    if(argc!=4 && argc!=5)return 2;
    int bound=std::stoi(argv[2]);std::ifstream f(argv[1]);Row r;std::vector<Row> rows;
    while(f>>r[0]){for(int i=1;i<6;++i)f>>r[i];for(int &p:r)--p;rows.push_back(r);}
    Trial t(rows);std::ofstream witness(argv[3]);
    for(int p=0;p<66;++p){
        int status=t.run(p,bound,argc==5?std::stoul(argv[4]):0);
        std::cout<<p+1<<' '<<status<<' '<<t.pool.size()<<' '<<t.nodes<<'\n'<<std::flush;
        if(status==1)for(int id:t.chosen){
            witness<<p+1;for(Mask z=t.pool[id].mask;z;z&=z-1)witness<<' '<<first(z)+1;witness<<'\n';
        }
    }
    return 0;
}
