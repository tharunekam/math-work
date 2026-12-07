// Primary all-height even-seed sieve. Standard C++17, exact unsigned arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
using U=unsigned __int128;using V=uint64_t;
constexpr int P=104,F=60,J=20,L=12;
const U Q=U(1)<<P;
U ceildiv(U a,U b){return a/b+(a%b!=0);}
U parse(std::string s){U x=0;for(char c:s)x=x*10+(c-'0');return x;}
std::string show(U x){if(!x)return"0";std::string s;while(x){s.push_back('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
struct State{
 std::array<U,J+1> sn{},tn{};
 std::array<V,L+1> sm{},tm{};
 V sbits=0,tbits=0;int sc=0,tc=0;long long ss=0,ts=0;
};
struct Work{
 int c,b,R,H,js,jt;bool small;
 long long delta;U fl,fu,bs,bt;
 V nodes=0,open=0,samples=0,full=0,digest=1469598103934665603ULL;int last=0;
 static constexpr V budget=3000000;
 void mix(V x){digest^=x;digest*=1099511628211ULL;}
 void sample(const State&s){
  std::cout<<"sample "<<c<<" "<<b<<" "<<H<<" "<<s.sc<<" "<<s.tc<<" "<<s.sbits<<" "<<s.tbits<<" "<<s.sm[0]<<" "<<s.tm[0]<<" "<<show(s.sn[0])<<" "<<show(s.tn[0])<<"\n";
  samples++;
 }
 void add(State&s,bool ord,int e){
  auto&mom=ord?s.sm:s.tm;auto&norm=ord?s.sn:s.tn;
  int start=ord?1:3,jn=ord?js:jt;
  for(int i=0;i<L;i++)mom[i]+=(mom[i+1]*V(start+i))<<e;
  for(int i=0;i<jn;i++)norm[i]+=norm[i+1]>>e;
  if(ord){s.sc++;s.ss+=e;s.sbits|=V(1)<<e;}else{s.tc++;s.ts+=e;s.tbits|=V(1)<<e;}
 }
 U future(U base,int terminal,int left,int e){
  if(!left)return 0;
  if(left<=16){U z=U(1)<<left;return ceildiv(2*base*(z-1),U(terminal)<<(e-1+left));}
  return ceildiv(2*base,U(terminal)<<(e-1));
 }
 void visit(const State&s,int e){
  nodes++;last=std::max(last,e);mix(V(e)*65537+s.sc*257+s.tc);
  int ls=c-s.sc,lt=b-s.tc;if(ls<0||lt<0)return;
  if(ls==0&&s.ss-delta<s.ts+1LL*lt*e+1LL*lt*(lt-1)/2)return;
  if(lt==0&&s.ts+delta<s.ss+1LL*ls*e+1LL*ls*(ls-1)/2)return;
  U su=s.sn[0]+4*(s.sc+1)+(s.sc>J?1:0)+future(bs,c,ls,e);
  U tu=s.tn[0]+4*(s.tc+1)+(s.tc>J?1:0)+future(bt,b+2,lt,e);
  if(s.sn[0]>tu||s.tn[0]>su)return;
  if((nodes&16383)==1)sample(s);
  if(ls==0&&lt==0){full++;sample(s);std::cout<<"full "<<c<<" "<<b<<" "<<R<<" "<<H<<" "<<s.sbits<<" "<<s.tbits<<"\n";return;}
  if(e>=F||nodes>=budget){open++;std::cout<<"open "<<c<<" "<<b<<" "<<R<<" "<<H<<" "<<e<<" "<<s.sbits<<" "<<s.tbits<<" "<<(e>=F?"depth":"budget")<<"\n";return;}
  int parity=((s.sm[0]-s.tm[0])>>e)&1;
  for(int x=0;x<=1;x++){int y=x^parity;if((x&&!ls)||(y&&!lt))continue;State t=s;if(x)add(t,true,e);if(y)add(t,false,e);visit(t,e+1);}
 }
 void run(){
  small=c<b+2;delta=small?H-1:-H-1;
  js=std::min(J,c);jt=std::min(J,b);
  bs=small?Q:fu;bt=small?fu:Q;
  State s;s.sm.fill(1);s.tm.fill(1);s.sn[0]=small?Q:fl;s.tn[0]=small?fl:Q;
  for(int j=1;j<=js;j++)s.sn[j]=s.sn[j-1]/(c-j+1);
  for(int j=1;j<=jt;j++)s.tn[j]=s.tn[j-1]/(b+2-j+1);
  add(s,true,R);add(s,false,R);sample(s);visit(s,R+1);
 }
};
int main(){
 assert(13*14/2>=64);
 V cases=0,nodes=0,open=0,samples=0,full=0,digest=1469598103934665603ULL;int last=0;
 std::string lo,hi;
 while(true){
  Work w;if(!(std::cin>>w.c>>w.b>>w.R>>w.H>>lo>>hi))break;w.fl=parse(lo);w.fu=parse(hi);
  assert(w.R>=1&&w.R<F&&w.c>=2&&w.b>=2&&!(w.c%2)&&!(w.b%2));
  assert(w.c!=w.b+2&&w.fl>=Q/2&&w.fu<=2*Q);
  w.run();cases++;nodes+=w.nodes;open+=w.open;samples+=w.samples;full+=w.full;last=std::max(last,w.last);
  digest^=w.digest+V(w.c)*65537+w.b;digest*=1099511628211ULL;
  std::cout<<"row "<<w.c<<" "<<w.b<<" "<<w.R<<" "<<w.H<<" "<<w.nodes<<" "<<w.last<<" "<<w.open<<" "<<w.full<<" "<<w.digest<<"\n";
 }
 std::cout<<"summary "<<cases<<" "<<nodes<<" "<<last<<" "<<open<<" "<<samples<<" "<<full<<" "<<digest<<"\n";
}
