// Numerical diagnostic for a strip of rungs of length five under reciprocal active roots.
// Adapted from verification/session-a615/perfect/seven.cpp.
// No external libraries. A numerical search does not certify a Lean result.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <chrono>
using W=uint64_t;
constexpr W one(int v){return W(1)<<(v%35);}
constexpr int opp(int v){return v<35?35:0;}
constexpr W all=(W(1)<<35)-1;
int pop(W w){return __builtin_popcountll(w);}
int next(W &w){int k=__builtin_ctzll(w);w&=w-1;return k;}
struct G{
 W n[70]{}; int used[2]{};
 int fresh(int color){return 35*color+used[color]++;}
 void add(int x,int y){n[x]|=one(y);n[y]|=one(x);}
 W hop(W s,int off)const{
  W t=0;
  while(s)t|=n[off+next(s)];
  return t;
 }
 W within(int x,int k)const{
  W r=one(x);int off=x<35?0:35;
  for(int i=0;i<k;++i){r=hop(r,off);off=35-off;}
  return r;
 }
};
using Path=std::array<int,6>;
Path rung[1000];
auto startTime=std::chrono::steady_clock::now();
double secs(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-startTime).count();}
// Adapted from the V8 Hall/transport prototype in domains, with external rail pairs.
using Word=W;
using Rows=std::array<Word,35>;
using std::array;
int take(W &w){return next(w);}
int first(W w){return __builtin_ctzll(w);}
constexpr W bit(int i){return W(1)<<i;}
struct State {
    int length=0;
    array<Rows,2> adj{},required{};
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
    bool distantDomains(array<Rows,2>& options,int threshold) const {
        constexpr Word universe=(Word(1)<<35)-1;
        array<Rows,2> near{},upperNear{},possible{},mandatory{};
        array<Rows,2> over{},fixed=adj;
        for(int s=0;s<2;s++)for(int v=0;v<35;v++)
            over[s][v]=fixed[s][v]|options[s][v];
        for(int s=0;s<2;s++){
            for(int v=0;v<35;v++){
                near[s][v]=hop(fixed[s][v],fixed[1-s])&~bit(v);
                upperNear[s][v]=hop(over[s][v],over[1-s])&~bit(v);
            }
            for(int v=0;v<35;v++){
                possible[s][v]=universe&~(bit(v)|near[s][v]|hop(near[s][v],near[s]));
                mandatory[s][v]=required[s][v]|(universe&~(bit(v)|upperNear[s][v]|hop(upperNear[s][v],upperNear[s])));
            }
        }
        int owner[2][35];
        for(auto &row:owner)for(int &x:row)x=-1;
        for(int i=0;i<length;i++){
            int u=rung[i][0],v=rung[i][5];
            if(u>=35)std::swap(u,v);
            if((owner[0][v%35]>=0 && owner[0][v%35]!=u)||
               (owner[1][u]>=0 && owner[1][u]!=v%35))return false;
            owner[0][v%35]=u;
            owner[1][u]=v%35;
        }
        for(int round=0;round<12;round++){
            bool changed=false;
            if(round>0){
                State virtualGraph=*this;
                virtualGraph.adj=fixed;
                for(int x=0;x<35;x++)if(options[0][x]){
                    Word cut=virtualGraph.forbidden(0,x)&options[0][x]&~fixed[0][x];
                    if(cut){
                        changed=true;options[0][x]&=~cut;over[0][x]&=~cut;
                        while(cut){
                            int z=take(cut);
                            options[1][z]&=~bit(x);over[1][z]&=~bit(x);
                        }
                    }
                }
            }
            // Propagate known true incidence bits and degree-three closure without
            // mutating the actual search state. Forced choices remain branchable.
            for(int s=0;s<2;s++)for(int x=0;x<35;x++){
                if((fixed[s][x]&~over[s][x])||pop(fixed[s][x])>3||pop(over[s][x])<3)
                    return false;
                if(pop(fixed[s][x])==3){
                    Word cut=over[s][x]&~fixed[s][x];
                    if(cut){
                        changed=true;
                        options[s][x]&=~cut;over[s][x]&=~cut;
                        while(cut){
                            int z=take(cut);
                            options[1-s][z]&=~bit(x);over[1-s][z]&=~bit(x);
                        }
                    }
                }
                if(pop(over[s][x])==3){
                    Word forced=over[s][x]&~fixed[s][x];
                    if(forced){
                        changed=true;fixed[s][x]|=forced;
                        while(forced)fixed[1-s][take(forced)]|=bit(x);
                    }
                }
            }
            for(int s=0;s<2;s++){
                for(int v=0;v<35;v++){
                    near[s][v]=hop(fixed[s][v],fixed[1-s])&~bit(v);
                    upperNear[s][v]=hop(over[s][v],over[1-s])&~bit(v);
                }
                for(int v=0;v<35;v++){
                    possible[s][v]&=universe&~(bit(v)|near[s][v]|hop(near[s][v],near[s]));
                    mandatory[s][v]|=universe&~(bit(v)|upperNear[s][v]|hop(upperNear[s][v],upperNear[s]));
                }
            }
            for(int s=0;s<2;s++)for(int v=0;v<35;v++){
                const Word oldDomain=possible[s][v];
                Word domain=oldDomain,must=mandatory[s][v];
                if((must&~domain)||pop(must)>4||pop(domain)<4)return false;
                // If v~z and y D v then y has a neighbor in D'(z), by DB=BD'.
                // Remove y from this row whenever even the overgraph misses it.
                for(Word zs=fixed[s][v];zs;){
                    const int z=take(zs);
                    domain&=hop(possible[1-s][z],over[1-s]);
                }
                if((must&~domain)||pop(domain)<4)return false;
                // Apply the same implication to optional incidences v~z when y is mandatory.
                for(Word ys=must;ys;){
                    const int y=take(ys);
                    Word allowedZ=hop(over[s][y],possible[1-s]);
                    if(fixed[s][v]&~allowedZ)return false;
                    Word cut=options[s][v]&~allowedZ;
                    if(cut){
                        changed=true;
                        options[s][v]&=~cut;over[s][v]&=~cut;
                        while(cut){
                            int z=take(cut);
                            options[1-s][z]&=~bit(v);over[1-s][z]&=~bit(v);
                        }
                    }
                }
                // A possible D-row must give an E=DB=BD' support of size
                // >=12 (e4) or >=11 (e5), containing all known memberships.
                Word requiredE=hop(fixed[s][v],mandatory[1-s]);
                Word allowedE=hop(over[s][v],possible[1-s]);
                const int minSupport=threshold==1?12:(threshold==2?11:9);
                if((requiredE&~allowedE)||pop(allowedE)<minSupport||pop(requiredE)>12)return false;
                int spent=0,forcedLine=-1;
                for(Word xs=must;xs;){
                    int u=take(xs);
                    for(Word ys=xs&near[s][u];ys;){
                        int w=take(ys);spent++;
                        Word shared=fixed[s][u]&fixed[s][w];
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
                if(pop(domain)<=12){
                    int vs[12],n=0;for(Word ws=domain;ws;)vs[n++]=take(ws);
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
                                Word shared=fixed[s][chosen[i]]&fixed[s][chosen[j]];
                                if(shared)defect=first(shared);
                            }
                        if(cost>=threshold)continue;
                        if(threshold==2&&defect>=0&&
                           ((owner[s][defect]>=0&&owner[s][defect]!=v)||
                            (owner[1-s][v]>=0&&owner[1-s][v]!=defect)))continue;
                        const Word lowerE=requiredE|hop(set,fixed[s]);
                        const Word upperE=allowedE&hop(set,over[s]);
                        if((lowerE&~upperE)||pop(upperE)<minSupport||pop(lowerE)>12)continue;
                        bool hallOk=true;
                        const int loss=12-minSupport;
                        for(int i=0;i<4&&hallOk;i++){
                            Word a=over[s][chosen[i]]&upperE;
                            if(pop(a)<3){hallOk=false;break;}
                            for(int j=i+1;j<4&&hallOk;j++){
                                Word b=a|(over[s][chosen[j]]&upperE);
                                if(pop(b)<6-loss){hallOk=false;break;}
                                for(int k=j+1;k<4;k++)if(pop(b|(over[s][chosen[k]]&upperE))<9-loss){
                                    hallOk=false;break;
                                }
                            }
                        }
                        for(Word zs=fixed[s][v];zs&&hallOk;){
                            int i=take(zs);
                            Word a=possible[1-s][i]&upperE;
                            if(pop(a)<4){hallOk=false;break;}
                            for(Word ts=zs;ts;){
                                int j=take(ts);
                                if(pop(a|(possible[1-s][j]&upperE))<8-loss){hallOk=false;break;}
                            }
                        }
                        if(!hallOk)continue;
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
            // Exact equality of entrywise DB and BD' constrains their intervals.
            // Iterate over both sides, so each direction can force the other.
            const int cap=threshold==1?1:(threshold==2?2:3);
            for(int s=0;s<2;s++)for(int x=0;x<35;x++)for(int z=0;z<35;z++){
                const Word leftKnown=mandatory[s][x]&fixed[1-s][z];
                const Word rightPossible=over[s][x]&possible[1-s][z];
                const int lower=pop(leftKnown),rawUpper=pop(rightPossible);
                const bool pair=owner[s][z]==x;
                const int upper=std::min((!pair&&(owner[s][z]>=0||owner[1-s][x]>=0))?1:cap,rawUpper);
                if(pair && rawUpper<2)return false;
                if(lower>upper)return false;
                if(lower==upper){
                    // No further left-hand pairs may become true.
                    Word removed=(possible[s][x]&fixed[1-s][z])&~leftKnown;
                    if(removed){
                        changed=true;possible[s][x]&=~removed;
                        while(removed)possible[s][take(removed)]&=~bit(x);
                    }
                    Word cut=(mandatory[s][x]&options[1-s][z])&~leftKnown;
                    if(cut){
                        changed=true;
                        options[1-s][z]&=~cut;over[1-s][z]&=~cut;
                        while(cut){
                            int y=take(cut);
                            options[s][y]&=~bit(z);over[s][y]&=~bit(z);
                        }
                    }
                }
                if(lower==rawUpper||(pair&&rawUpper==2)){
                    // Every possible right-hand pair is mandatory.
                    Word requireB=rightPossible&~fixed[s][x];
                    if(requireB){
                        changed=true;fixed[s][x]|=requireB;
                        while(requireB)fixed[1-s][take(requireB)]|=bit(x);
                    }
                    Word forced=rightPossible&~mandatory[1-s][z];
                    if(forced){
                        changed=true;mandatory[1-s][z]|=forced;
                        while(forced)mandatory[1-s][take(forced)]|=bit(z);
                    }
                }
            }
            if(!changed)break;
        }
        for(int s=0;s<2;s++)for(int v=0;v<35;v++)
            if((mandatory[s][v]&~possible[s][v])||pop(mandatory[s][v])>4||pop(possible[s][v])<4)
                return false;
        return true;
    }

};
long long residual=0,solutions=0,overruns=0;
long long sublimit=500000;
void fill(const G& g,int d){
 if(residual>=sublimit||secs()>120){overruns++;return;}
 residual++;
 State s;
 s.length=d;
 W room[2]={all,all};
 for(int i=0;i<70;i++){
   s.adj[i/35][i%35]=g.n[i];
   if(pop(g.n[i])==3)room[i/35]&=~one(i);
 }
 for(int i=1;i<d;i++)for(int p:{0,1,4,5}){
  int u=rung[i][p],v=rung[i-1][5-p];
  s.required[u/35][u%35]|=one(v);s.required[v/35][v%35]|=one(u);
 }
 array<Rows,2> opts{};
 for(W r=room[0];r;){
   int x=take(r);W ys=room[1]&~s.forbidden(0,x);
   if(pop(ys)+pop(g.n[x])<3)return;
   opts[0][x]=ys;
   while(ys)opts[1][take(ys)]|=bit(x);
 }
 if(!s.distantDomains(opts,2))return;
 if(!room[0]&&!room[1]){solutions++;return;}
 W best=0;int pick=-1,score=999;
 for(int t:{0,1})for(W r=room[t]&((W(1)<<g.used[t])-1);r;){
    int x=take(r);W choices=opts[t][x];
    int left=3-pop(g.n[x+35*t]);
    if(pop(choices)<left)return;
    W existing=(W(1)<<g.used[1-t])-1;
    W fresh=choices&~existing;
    W distinct=(choices&existing)|(fresh?bit(first(fresh)):0);
    int rank=(pop(choices)==left?0:100*pop(distinct))+20*left+pop(choices);
    if(rank<score){score=rank;best=distinct;pick=35*t+x;}
 }
 // A component already saturated on both sides cannot connect to fresh vertices.
 // A cubic incidence graph under these hypotheses is connected by the 31-ball.
 if(pick==-1)return;
 while(best){
    G b=g;int y=opp(pick)+take(best);
    if(y%35>=g.used[y/35]){
      if(y%35!=g.used[y/35])std::abort();
      b.fresh(y/35);
    }
    b.add(pick,y);fill(b,d);
 }
}


bool connect(G& g, int x, int y){
 if(x/35==y/35)std::abort();
 if(g.n[x]&one(y))return true;
 if(pop(g.n[x])>=3||pop(g.n[y])>=3||g.within(x,7)&one(y))return false;
 g.add(x,y);return true;
}
long long total=0,n=0,notFinished=0,modelCount=0;
void solve(const G& g,int d){
  for(int i=1;i<d;i++)for(int p:{0,1,4,5}){
    int x=rung[i][p],y=rung[i-1][5-p];
    if(g.within(x,4)&one(y))return;
  }
  residual=overruns=solutions=0;fill(g,d);
  total+=residual;n++;notFinished+=overruns;modelCount+=solutions;
  std::printf("prefix %lld size %d %d last",n,g.used[0],g.used[1]);
  for(int x:rung[d-1])std::printf(" %d",x);
  std::printf(" states %lld over %lld solutions %lld seconds %.4f\n",residual,overruns,solutions,secs());
  std::fflush(stdout);
}

int stopAt=7;
// Prior columns are disjoint. The last can coincide only with column zero
// if d is the smallest spacing between any two intersecting columns.
void last(const G& g,int d,int p,bool hit){
 if(p==6){if(hit || d==stopAt)solve(g,d+1);return;}
 auto branch=[&](int x,bool fresh){
  G b=g;
  if(fresh)x=b.fresh((d+p)%2);
  for(int j=0;j<p;j++)if(x==rung[d][j])return;
  if(p>0&&!connect(b,x,rung[d][p-1]))return;
  if((p==0||p==5)&&!connect(b,x,rung[d-1][p]))return;
  rung[d][p]=x;
  last(b,d,p+1,hit||!fresh);
 };
 for(int q=0;q<6;q++){
  int sum=p+q;
  if((d+q+p)%2!=0||d+std::min(sum,10-sum)<10)continue;
  branch(rung[0][q],false);
 }
 branch(-1,true);
}
int main(int argc,char**argv){
 if(argc>1)stopAt=std::atoi(argv[1]);
 if(stopAt<5||stopAt>10)return 2;
 G g;
 for(int d=0;d<=stopAt;d++){
  if(d>=5){
    long long prev=n,count=total;
    last(g,d,0,false);
    std::printf("gap %d branches %lld states %lld seconds %.4f\n",d,n-prev,total-count,secs());
  }
  for(int p=0;p<6;p++){
    int x=g.fresh((d+p)%2);
    rung[d][p]=x;
    if(p>0&&!connect(g,x,rung[d][p-1]))return 2;
    if(d>0&&(p==0||p==5)&&!connect(g,x,rung[d-1][p]))return 2;
  }
 }
 std::printf("branches %lld total %lld over %lld solutions %lld seconds %.4f\n",
   n,total,notFinished,modelCount,secs());
 return notFinished?3:modelCount?4:0;
}
