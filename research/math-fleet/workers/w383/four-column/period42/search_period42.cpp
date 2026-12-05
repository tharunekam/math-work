#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
using U=std::uint64_t;
struct Search {
 int p,goal,maxDepth=0;U mask,budget,vis=0,raw=0,bestA=0,bestB=0;std::array<U,239> guideA{},guideB{};bool stopped=false;
 U rot(U x,int d=1)const{return d==p?x:((x>>d)|(x<<(p-d)))&mask;}
 U succ(U x)const{return ((x<<1)|(x>>(p-1)))&mask;}
 U rep(U x)const{U r=0;for(int t=0;t<p;t+=7)r|=x<<t;return r;}
 bool tally(U a,U b,int d){
  if(d>maxDepth){maxDepth=d;bestA=a;bestB=b;if(d%10==0||d>=239){std::printf("depth %d p %d vis %llu pair %llu %llu\n",d,p,(unsigned long long)vis,(unsigned long long)a,(unsigned long long)b);std::fflush(stdout);}}
  if(d>=goal){std::printf("WITNESS %d %d %llu %llu\n",p,d,(unsigned long long)a,(unsigned long long)b);return true;}
  return false;
 }
 bool dfs(U a,U b,int d){
  if(++vis>budget){stopped=true;return false;}
  if(tally(a,b,d))return true;
  U q=a^rot(b);if(b&~q)return false;
  U y=q&~b&mask,x=mask&~(b|y);
  if(tally(b,y,d+1))return true;
  if((y&rot(x))||(y&rot(b)&rot(y,2)))return false;
  U required=succ(y)&b;
  U free=b&~(required|succ(required)|rot(required)|rot(y));
  int stab=p;for(int k=7;k<p;k+=7)if(p%k==0&&rot(a,k)==a&&rot(b,k)==b){stab=k;break;}
  U preferred=~U(0); if(p%21==0 && d<238){
     for(int k=0;k<21;k+=7){auto rr=[&](U x){return k?rot(x,k):x;};
       if(a==rr(guideA[d]) && b==rr(guideB[d])){
        U v=rr(guideB[d+1]);if(dfs(b,v,d+1))return true;preferred=v;break;
       }
     }
  }
  auto gen=[&](auto&&self,U choices,U c)->bool{
    if(stopped)return false;
    if(choices){U bit=choices & -choices; U rest=choices^bit;
      if(self(self,rest,c))return true;
      return self(self,rest&~(succ(bit)|rot(bit)),c|bit);
    }
    raw++;if(c==preferred)return false;
    for(int k=stab;k<p;k+=stab)if(rot(c,k)<c)return false;
    return dfs(b,c,d+1);
  };
  return gen(gen,free,y|required);
 }
};
int main(int n,char**v){if(n!=4)return 2;Search s;s.p=atoi(v[1]);s.goal=atoi(v[2]);s.budget=strtoull(v[3],0,10);
 if(s.p<7||s.p>63||s.p%7)return 2;s.mask=(U(1)<<s.p)-1;
 if(s.p%21==0){U a=98307,b=1717392;for(int d=238;d>=0;--d){
    U A=0,B=0;for(int v=0;v<s.p;v+=21){A|=a<<v;B|=b<<v;}s.guideA[d]=A;s.guideB[d]=B;
    U next=((a>>1)|((a&1)<<20))^(a|b);b=a;a=next;
 }}
 bool ok=s.dfs(s.rep(61),s.rep(85),0);printf("end p=%d visits=%llu raw=%llu max=%d stopped=%d witness=%d\n",s.p,(unsigned long long)s.vis,(unsigned long long)s.raw,s.maxDepth,s.stopped,ok);std::printf("bestpair %llu %llu\n",(unsigned long long)s.bestA,(unsigned long long)s.bestB);}
