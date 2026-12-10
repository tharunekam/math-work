// Experimental distant-domain pruning. The new negative leaves have no Lean replay yet.
// Emit a preorder decision tree using the W878 Classifier's split, symSplit,
// deadPoint, deadLine and model constructors. Every pruning assertion is also
// tested by the independent Lean replay. See sym_render.py for wire format.
#include <algorithm>
#include <chrono>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <tuple>
using std::array;
using Word = uint64_t;
constexpr Word leftHalf = 255, rightHalf = 65280, leaves = 65535;
constexpr Word extras = Word(15) << 31, active = leaves | extras;
constexpr Word bit(int i) { return Word(1) << i; }
int pop(Word w) {return __builtin_popcountll(w);}
int first(Word w) {return __builtin_ctzll(w);}
int take(Word& w) {int i=first(w);w&=w-1;return i;}
using Rows = array<Word,35>;
struct State {
    array<Rows,2> adj{}, forb{};
    array<Word,2> room{active,active};
    void update(int p,int l,bool yes,bool add) {
        auto &m=yes?adj:forb;
        m[0][p]^=bit(l);m[1][l]^=bit(p);
        if(yes){
            if(pop(m[0][p])==(add?3:2))room[0]^=bit(p);
            if(pop(m[1][l])==(add?3:2))room[1]^=bit(l);
        }
    }
    void initialize(int mask) {
        auto edge=[&](int p,int l){update(p,l,true,true);};
        edge(20,26);
        for(int i=0;i<2;i++){edge(20,24+i);edge(21+i,26);}
        for(int i=0;i<4;i++){edge(16+i,24+i/2);edge(21+i/2,27+i);}
        for(int i=0;i<8;i++){edge(16+i/2,16+i);edge(23+i,27+i/2);}
        for(int i=0;i<16;i++){edge(i,16+i/2);edge(23+i/2,i);}
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            update(31+i,31+j,bool(mask&(1<<(4*i+j))),true);
        room[0]&=active;room[1]&=active;
    }
    static Word hop(Word seen,const Rows &rows) {
        Word result=0;while(seen)result|=rows[take(seen)];return result;
    }
    Word forbidden(int side,int v) const {
        const auto &a=adj[side],&b=adj[1-side];
        Word s1=a[v],v0=bit(v),s2=hop(s1,b)&~v0,s3=hop(s2,a)&~s1;
        Word s4=hop(s3,b)&~(s2|v0),s5=hop(s4,a)&~(s3|s1);
        Word s6=hop(s5,b)&~(s4|s2|v0),s7=hop(s6,a);
        return s1|s3|s5|s7;
    }
    // A full binary edge ball has 31 points and 31 lines. The two
    // endpoints may be selected only when no known degree-deficient vertex
    // lies within three steps. A new 4x4 residual degree >=2 rules out the
    // perfect-matching residual class after rerooting at the returned edge.
    std::pair<int,int> nonmatchingRoot() const {
        constexpr Word universe=(Word(1)<<35)-1;
        Word badP=room[0], badL=room[1];
        for(int t=0;t<3;t++){
            Word newP=badP|hop(badL,adj[1]);
            badL|=hop(badP,adj[0]);badP=newP;
        }
        for(Word ps=universe&~badP;ps;){
            int p=take(ps);
            for(Word ls=adj[0][p]&~badL;ls;){
                int l=take(ls);
                if(p==20 && l==26)continue;
                Word withinP=bit(p),withinL=bit(l);
                for(int t=0;t<4;t++){
                    Word nextP=withinP|hop(withinL,adj[1]);
                    withinL|=hop(withinP,adj[0]);withinP=nextP;
                }
                if(pop(withinP)!=31 || pop(withinL)!=31)continue;
                Word outsideP=universe&~withinP, outsideL=universe&~withinL;
                for(Word rows=outsideP;rows;){
                    Word ns=adj[0][take(rows)]&outsideL;
                    if(ns&(ns-1))return {p,l};
                }
                for(Word cols=outsideL;cols;){
                    Word ns=adj[1][take(cols)]&outsideP;
                    if(ns&(ns-1))return {p,l};
                }
            }
        }
        return {-1,-1};
    }
    // By E_P B = B E_L, two excess points of the same center
    // sharing any known line force some rooted nonperfect residual block.
    // An index >=35 denotes a line center and uses transposed incidence.
    std::pair<int,int> excessCollision(int threshold) const {
        constexpr Word universe=(Word(1)<<35)-1;
        Word bad[2]={room[0],room[1]};
        for(int t=0;t<3;t++){
            Word x=bad[0]|hop(bad[1],adj[1]);
            bad[1]|=hop(bad[0],adj[0]);bad[0]=x;
        }
        for(int s=0;s<2;s++) for(Word centers=universe&~bad[s];centers;){
            int v=take(centers);
            Word ball=bit(v);
            for(int t=0;t<2;t++)ball|=hop(hop(ball,adj[s]),adj[1-s]);
            if(pop(ball)!=31)continue;
            Word seen=0,twice=0;
            int pairs=0;
            for(Word tail=universe&~ball;tail;){
                Word row=adj[s][take(tail)];
                Word repeated=row&seen;
                pairs+=pop(repeated)+pop(row&twice);
                if(pairs>=threshold)return {35*s+v,first(repeated)};
                twice|=repeated;seen|=row;
            }
        }
        return {-1,-1};
    }
    // Returns false if a threshold collision is already known. Otherwise
    // erase candidate edges that would immediately force that threshold in a
    // center whose 31 non-excess points are fixed. The genuine completion
    // matching the remaining maximal class cannot use any erased candidate.
    bool boundOptions(array<Rows,2> &options,int threshold) const {
        constexpr Word universe=(Word(1)<<35)-1;
        Word bad[2]={room[0],room[1]};
        for(int t=0;t<3;t++){
            Word x=bad[0]|hop(bad[1],adj[1]);
            bad[1]|=hop(bad[0],adj[0]);bad[0]=x;
        }
        for(int s=0;s<2;s++)for(Word centers=universe&~bad[s];centers;){
            int v=take(centers);
            Word ball=bit(v);
            for(int t=0;t<2;t++)ball|=hop(hop(ball,adj[s]),adj[1-s]);
            if(pop(ball)!=31)continue;
            Word tail=universe&~ball,once=0,twice=0,three=0;int pairs=0;
            for(Word ts=tail;ts;){
                Word row=adj[s][take(ts)];
                pairs+=pop(row&once)+pop(row&twice);
                three|=row&twice;twice|=row&once;once|=row;
            }
            if(pairs>=threshold)return false;
            int gap=threshold-pairs;
            Word ban=gap==1?once:gap==2?twice:gap==3?three:0;
            if(!ban)continue;
            for(Word ts=tail;ts;){
                int u=take(ts);Word cut=ban&options[s][u];
                options[s][u]&=~cut;
                while(cut)options[1-s][take(cut)]&=~bit(u);
            }
        }
        return true;
    }
    // Actual same-side radius-four balls have exactly 31 vertices. The
    // overgraph is the union of marked edges and the current bidirectional
    // candidates. It includes every edge of every completion in scope.
    bool possibleBalls(array<Rows,2>& opt,bool useTail,bool useHall,int threshold,int& code) const {
        constexpr Word universe=(Word(1)<<35)-1;
        array<Rows,2> over{};
        for(int s=0;s<2;s++)for(int v=0;v<35;v++)over[s][v]=adj[s][v]|opt[s][v];
        for(int s=0;s<2;s++){
            Rows two{};
            for(int v=0;v<35;v++)two[v]=hop(over[s][v],over[1-s])|bit(v);
            for(int v=0;v<35;v++){
                Word tail=universe&~hop(two[v],two);
                if(pop(tail)>4){code=28500+35*s+v;return false;}
                if(useHall){
                    Word layer=hop(adj[s][v],adj[1-s])&~bit(v);
                    if(pop(layer)==6){
                        Word first7=layer|bit(v);
                        std::array<Word,6> front{};
                        int at=0;for(Word xs=layer;xs;)front[at++]=two[take(xs)]&~first7;
                        // In any completion each of the six known children
                        // contributes four distinct second-generation points.
                        std::array<Word,64> un{};
                        for(unsigned subset=1;subset<64;subset++){
                            unsigned firstBit=subset&-subset;
                            un[subset]=un[subset^firstBit]|front[first(firstBit)];
                            if(pop(un[subset])<4*pop(subset)){
                                code=30000+35*s+v;return false;
                            }
                        }
                    }
                }
                if(!useTail||pop(tail)<2)continue;
                Word once=0,twice=0,three=0;int pairs=0;
                for(Word ts=tail;ts;){
                    Word row=adj[s][take(ts)];
                    pairs+=pop(row&once)+pop(row&twice);
                    three|=row&twice;twice|=row&once;once|=row;
                }
                if(pairs>=threshold){code=29000+35*s+v;return false;}
                int gap=threshold-pairs;
                Word ban=gap==1?once:gap==2?twice:gap==3?three:0;
                if(!ban)continue;
                for(Word ts=tail;ts;){
                    int u=take(ts);Word cut=ban&opt[s][u];opt[s][u]&=~cut;
                    while(cut)opt[1-s][take(cut)]&=~bit(u);
                }
            }
        }
        return true;
    }
    // For the all-perfect residual case, a marked leaf's unique opposite-
    // tree neighbor fixes which of the two near-root point balls it misses.
    // Four missed leaves in the same set have pairwise disjoint neighborhoods.
    bool markOptions(array<Rows,2>& opt) const {
      for(int s=0;s<2;s++){
        unsigned marked=0;
        for(int i=0;i<16;i++)if(adj[s][i]&extras)marked|=1u<<i;
        if(pop(marked)>8)return false;
        std::array<int,16> par,comp,fixed{};
        par.fill(-1);comp.fill(-1);fixed.fill(-1);
        int count=0;
        for(unsigned rest=marked;rest;){
          int v=first(rest);
          int num=count++;par[v]=0;comp[v]=num;
          unsigned pending=1u<<v;
          while(pending){
            int x=first(pending);pending&=pending-1;rest&=~(1u<<x);
            Word cross=adj[s][x]&leaves;
            if(cross){
              if(pop(cross)!=1)return false;
              int color=int(bool(cross&rightHalf))^par[x];
              if(fixed[num]>=0 && fixed[num]!=color)return false;
              fixed[num]=color;
            }
            for(unsigned w=marked&~(1u<<x);w;w&=w-1){
              int z=first(w);
              if(!(adj[s][x]&adj[s][z]))continue;
              if(par[z]>=0){
                if(comp[z]!=num || par[z]==par[x])return false;
              }else{
                par[z]=1-par[x];comp[z]=num;pending|=1u<<z;
              }
            }
          }
        }
        std::array<int,16> allowed{};
        bool some=false;
        for(unsigned c=0;c<(1u<<count);c++){
          bool ok=true;for(int j=0;j<count;j++)
            if(fixed[j]>=0 && int(c>>j&1)!=fixed[j]){ok=false;break;}
          if(!ok)continue;
          unsigned color=0;
          for(unsigned w=marked;w;w&=w-1){
            int x=first(w);if(par[x]^int(c>>comp[x]&1))color|=1u<<x;
          }
          if(pop(color)>4||pop(marked^color)>4)continue;
          some=true;
          for(unsigned w=marked;w;w&=w-1){int x=first(w);allowed[x]|=1<<int(color>>x&1);}
        }
        if(!some)return false;
        Word claimed=0;
        for(unsigned w=marked;w;w&=w-1)claimed|=adj[s][first(w)]&leaves;
        for(unsigned w=marked;w;w&=w-1){
          int x=first(w);
          Word forbid=claimed;
          if(!(allowed[x]&1))forbid|=leftHalf;
          if(!(allowed[x]&2))forbid|=rightHalf;
          Word cut=opt[s][x]&forbid;opt[s][x]&=~cut;
          while(cut)opt[1-s][take(cut)]&=~bit(x);
        }
      }
      return true;
    }
    static bool admitsFour(Word candidates,const Rows &near,int threshold) {
        for(Word aa=candidates;aa;){
            int a=take(aa);
            for(Word bb=aa;bb;){
                int b=take(bb),ab=bool(near[a]&bit(b));
                if(ab>=threshold)continue;
                Word cc=bb;
                if(ab+1==threshold)cc&=~(near[a]|near[b]);
                while(cc){
                    int c=take(cc);
                    int cost=ab+bool(near[a]&bit(c))+bool(near[b]&bit(c));
                    if(cost>=threshold)continue;
                    // Vertices excluded from c's lower-cost domain might
                    // still be admissible for d; preserve the full order.
                    Word dd=bb&~(bit(c+1)-1);
                    if(cost+1==threshold){
                        if(dd&~(near[a]|near[b]|near[c]))return true;
                    } else while(dd){
                        int d=take(dd);
                        if(cost+bool(near[a]&bit(d))+bool(near[b]&bit(d))+bool(near[c]&bit(d))<threshold)
                            return true;
                    }
                }
            }
        }
        return false;
    }
    std::pair<int,int> forcedCollision(int threshold) const {
        constexpr Word universe=(Word(1)<<35)-1;
        for(int s=0;s<2;s++){
            Rows near{};
            for(int v=0;v<35;v++)near[v]=hop(adj[s][v],adj[1-s])&~bit(v);
            for(int v=0;v<35;v++){
                Word candidates=universe&~(bit(v)|near[v]|hop(near[v],near));
                // An independent four-set always exists in a graph of maximum
                // degree 6 on 22 or more vertices (greedy independent set).
                if(pop(candidates)>=22)continue;
                if(!admitsFour(candidates,near,threshold))return {35*s+v,0};
            }
        }
        return {-1,-1};
    }

    // DIAGNOSTIC ONLY: not yet part of a Lean-verified checker.
    // D rows have exactly four entries. Their lower/upper domains come
    // respectively from the upper/marked radius-four balls.
    bool distantDomains(const array<Rows,2>& options,int threshold) const {
        constexpr Word universe=(Word(1)<<35)-1;
        array<Rows,2> near{},upperNear{},possible{},mandatory{};
        array<Rows,2> over{};
        for(int s=0;s<2;s++)for(int v=0;v<35;v++)
            over[s][v]=adj[s][v]|options[s][v];
        for(int s=0;s<2;s++){
            for(int v=0;v<35;v++){
                near[s][v]=hop(adj[s][v],adj[1-s])&~bit(v);
                upperNear[s][v]=hop(over[s][v],over[1-s])&~bit(v);
            }
            for(int v=0;v<35;v++){
                possible[s][v]=universe&~(bit(v)|near[s][v]|hop(near[s][v],near[s]));
                mandatory[s][v]=universe&~(bit(v)|upperNear[s][v]|hop(upperNear[s][v],upperNear[s]));
            }
        }
        int owner[2][35];
        for(auto &row:owner)for(int &x:row)x=-1;
        for(int round=0;round<16;round++){
            bool changed=false;
            for(int s=0;s<2;s++)for(int v=0;v<35;v++){
                const Word oldDomain=possible[s][v];
                Word domain=oldDomain,must=mandatory[s][v];
                if((must&~domain)||pop(must)>4||pop(domain)<4)return false;
                int spent=0,forcedLine=-1;
                for(Word xs=must;xs;){
                    int u=take(xs);
                    for(Word ys=xs&near[s][u];ys;){
                        int w=take(ys);spent++;
                        Word shared=adj[s][u]&adj[s][w];
                        if(shared)forcedLine=first(shared);
                    }
                }
                if(spent>=threshold)return false;
                for(Word xs=domain&~must;xs;){
                    int u=take(xs);
                    if(spent+pop(near[s][u]&must)>=threshold)domain&=~bit(u);
                }
                if(pop(domain)<4)return false;
                Word uni=domain,inter=must;
                int commonDefect=forcedLine;
                if(pop(domain)<=22){
                    int vs[22],n=0;for(Word ws=domain;ws;)vs[n++]=take(ws);
                    bool any=false,finished=false;
                    uni=0;inter=domain;commonDefect=-1;
                    for(int ia=0;ia<n&&!finished;ia++)
                    for(int ib=ia+1;ib<n&&!finished;ib++)
                    for(int ic=ib+1;ic<n&&!finished;ic++)
                    for(int id=ic+1;id<n;id++){
                        const int chosen[4]={vs[ia],vs[ib],vs[ic],vs[id]};
                        Word set=bit(chosen[0])|bit(chosen[1])|bit(chosen[2])|bit(chosen[3]);
                        if(must&~set)continue;
                        int cost=0,defect=-1;
                        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
                            if(near[s][chosen[i]]&bit(chosen[j])){
                                cost++;
                                Word shared=adj[s][chosen[i]]&adj[s][chosen[j]];
                                if(shared)defect=first(shared);
                            }
                        if(cost>=threshold)continue;
                        if(threshold==2&&defect>=0&&
                           ((owner[s][defect]>=0&&owner[s][defect]!=v)||
                            (owner[1-s][v]>=0&&owner[1-s][v]!=defect)))continue;
                        if(!any)commonDefect=defect;
                        else if(commonDefect!=defect)commonDefect=-2;
                        any=true;uni|=set;inter&=set;
                        if(uni==domain&&inter==must&&(threshold!=2||commonDefect<0)){
                            finished=true;break;
                        }
                    }
                    if(!any)return false;
                }
                if(threshold==2&&commonDefect>=0){
                    if((owner[s][commonDefect]>=0&&owner[s][commonDefect]!=v)||
                       (owner[1-s][v]>=0&&owner[1-s][v]!=commonDefect))return false;
                    if(owner[s][commonDefect]!=v||owner[1-s][v]!=commonDefect)changed=true;
                    owner[s][commonDefect]=v;owner[1-s][v]=commonDefect;
                }
                Word removed=oldDomain&~uni,added=inter&~must;
                if(removed||added)changed=true;
                possible[s][v]=uni;mandatory[s][v]=inter;
                while(removed){
                    int u=take(removed);
                    possible[s][u]&=~bit(v);
                }
                while(added){
                    int u=take(added);
                    mandatory[s][u]|=bit(v);
                }
            }
            if(!changed)break;
        }
        for(int s=0;s<2;s++)for(int v=0;v<35;v++)
            if((mandatory[s][v]&~possible[s][v])||pop(mandatory[s][v])>4||pop(possible[s][v])<4)
                return false;
        return true;
    }

    int checkBlock(int side,int v) const {
        if(v>=16)return 0;
        Word f=forb[side][v];
        int level=0;
        for(int s=1;s<=4;s++){
            int n=1<<s,start=(v>>s)<<s;
            for(int i=start;i<start+n;i++)
                if(adj[side][i]!=bit((side==0?16:23)+i/2)||forb[side][i]!=f)
                    return level;
            level=s;
        }
        return level;
    }
    int bestSym(int p,int l) const {
        int a=checkBlock(0,p),b=checkBlock(1,l);
        return a>b?4+a:b;
    }
    void orbitUpdate(int p,int l,int sym,bool add) {
        if(!sym){update(p,l,false,add);return;}
        int size=1<<((sym-1)%4+1),v=sym<=4?l:p;
        int base=(v/size)*size;
        for(int i=base;i<base+size;i++)
            if(sym<=4)update(p,i,false,add);else update(i,l,false,add);
    }
};
struct Solver {
    State graph;
    uint64_t limit=0,nodes=0,models=0, dead=0, sym=0;
    int depth=0,threshold=1;
    std::string prefix;
    bool truncated=false,preferExtra=true,reroot=false,excess=false,partial=false,propagate=false,colored=false,over=false,overTail=false,hall=false,domains=false;
    uint64_t redirected=0;
    std::chrono::steady_clock::time_point began=std::chrono::steady_clock::now();
    double maxSeconds=0;
    std::ofstream trace, positives;
    void emit(unsigned token) {
        if(trace){trace.put(char(token&255));trace.put(char(token>>8));}
    }
    void solve(int level) {
        if(truncated)return;
        if(maxSeconds>0 && (nodes&255)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count()>maxSeconds){truncated=true;return;}
        if(limit && nodes>=limit){truncated=true;return;}
        nodes++;depth=std::max(depth,level);
        array<Rows,2> choices{};
        for(Word wr=graph.room[0];wr;){
            int r=take(wr);
            Word cs=graph.room[1]&~(graph.forb[0][r]|graph.forbidden(0,r));
            choices[0][r]=cs;
            while(cs)choices[1][take(cs)]|=bit(r);
        }
        if(colored && !graph.markOptions(choices)){emit(28000);redirected++;return;}
        if(propagate && !graph.boundOptions(choices,threshold)){emit(27000);redirected++;return;}
        if(domains && !graph.distantDomains(choices,threshold)){emit(31000);redirected++;return;}
        int reason=0;
        if(over && !graph.possibleBalls(choices,overTail,hall,threshold,reason)){emit(reason);redirected++;return;}
        int bp=-1,bl=-1;
        auto best=std::make_tuple(2,100,2,100);
        for(int s=0;s<2;s++)for(Word vs=graph.room[s];vs;){
            int v=take(vs);Word cand=choices[s][v];
            int deficit=3-pop(graph.adj[s][v]);
            int slots=bool(cand&leftHalf)+bool(cand&rightHalf)+std::min(3,pop(cand&extras));
            if(slots<deficit){emit(35*s+v);dead++;return;}
            Word domain=cand;
            if(slots==deficit) {
                for(Word half:{leftHalf,rightHalf}){
                    Word cs=cand&half;
                    if(cs && pop(cs)<pop(domain))domain=cs;
                }
                if(cand&extras)domain=bit(first(cand&extras));
            }
            auto rate=std::make_tuple(int(preferExtra && v<31),pop(domain),int(v<31),v);
            if(rate<best){
                int z=first(domain);bp=s==0?v:z;bl=s==0?z:v;best=rate;
            }
        }
        if(partial){
            auto [x,y]=graph.forcedCollision(threshold);
            if(x>=0){emit(24000+x);redirected++;return;}
        }
        if(excess){
            auto [x,y]=graph.excessCollision(threshold);
            if(x>=0){emit(20000+35*x+y);redirected++;return;}
        }
        if(reroot){
            auto [x,y]=graph.nonmatchingRoot();
            if(x>=0){emit(16384+35*x+y);redirected++;return;}
        }
        if(bp<0){
            if(graph.room[0]||graph.room[1])std::abort();
            emit(65535);models++;
            if(positives){
                for(int i=0;i<35;i++)positives<<graph.adj[0][i]<<(i==34?'\n':' ');
            }
            return;
        }
        int symmetry=graph.bestSym(bp,bl);
        emit(70+(symmetry*35+bp)*35+bl);sym+=symmetry!=0;
        if(level>=int(prefix.size()) || prefix[level]=='Y'){
            graph.update(bp,bl,true,true);solve(level+1);graph.update(bp,bl,true,false);
        }
        if(truncated)return;
        if(level>=int(prefix.size()) || prefix[level]=='N'){
            graph.orbitUpdate(bp,bl,symmetry,true);solve(level+1);graph.orbitUpdate(bp,bl,symmetry,false);
        }
    }
};
int main(int argc,char**argv){
    if(argc<2||argc>6)return 1;
    int mask=std::stoi(argv[1]);
    Solver s;
    if(argc>2)s.limit=std::stoull(argv[2]);
    if(argc>3 && std::string(argv[3])!="-"){
        s.trace.open(std::string(argv[3])+".tokens", std::ios::binary);
        s.positives.open(std::string(argv[3])+".models");
        if(!s.trace||!s.positives)return 2;
    }
    if(argc>4)s.preferExtra=std::string(argv[4])=="extras";
    if(argc>5){
        std::string mode=argv[5];if(mode!="reroot" && mode!="excess" && mode!="partial" && mode!="propagate" && mode!="colored" && mode!="over" && mode!="overtail" && mode!="hall" && mode!="domains")return 2;
        if(mode=="reroot" && mask!=4680)return 2;
        switch(pop(mask)){case 4:s.threshold=1;break;case 5:s.threshold=2;break;case 6:s.threshold=4;break;case 7:if(mode!="over" && mode!="hall")return 2;break;default:return 2;}
        s.reroot=mode=="reroot";s.excess=mode=="excess";s.partial=mode=="partial";s.propagate=mode=="propagate" || mode=="colored" || mode=="domains";s.domains=mode=="domains";s.colored=mode=="colored";
        s.hall=mode=="hall";s.over=mode=="over" || mode=="overtail" || s.hall;s.overTail=mode=="overtail";
        if(s.colored && mask!=4680)return 2;
    }
    if(const char* prefix=std::getenv("CAGE_TRACE_PREFIX")){
        s.prefix=prefix;if(s.trace.is_open()||s.prefix.find_first_not_of("YN")!=std::string::npos)return 2;
    }
    if(const char* seconds=std::getenv("CAGE_MAX_SECONDS"))s.maxSeconds=std::stod(seconds);
    s.graph.initialize(mask);
    if(const char* cross=std::getenv("CAGE_CROSS_SEED")){
        std::string crossMode=cross;if(crossMode!="path3" && crossMode!="longest")return 2;
        s.graph.update(0,0,true,true);
        s.graph.update(0,8,true,true);
        s.graph.update(8,0,true,true);
        if(crossMode=="longest"){
            int e=pop(mask);if(e>=5)s.graph.update(12,8,true,true);
            if(e>=6)s.graph.update(12,4,true,true);
            if(e>=7)s.graph.update(4,4,true,true);
        }
    }
    s.solve(0);
    std::cout<<"{\"mask\":"<<mask<<",\"nodes\":"<<s.nodes<<",\"dead\":"<<s.dead
             <<",\"models\":"<<s.models<<",\"sym_splits\":"<<s.sym<<",\"depth\":"<<s.depth
             <<",\"reroots\":"<<s.redirected<<",\"complete\":"<<(s.truncated?"false":"true")<<"}\n";
}
