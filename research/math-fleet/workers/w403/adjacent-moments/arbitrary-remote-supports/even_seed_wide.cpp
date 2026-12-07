// Primary all-height even-seed sieve. Standard C++17, exact unsigned arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
using V=uint64_t;

struct U{
 std::array<uint64_t,16> a{};
 U(uint64_t x=0){a[0]=x;}
 bool zero()const{for(auto w:a)if(w)return false;return true;}
 friend bool operator==(const U&x,const U&y){return x.a==y.a;}
 friend bool operator!=(const U&x,const U&y){return !(x==y);}
 friend bool operator<(const U&x,const U&y){for(int i=15;i>=0;i--)if(x.a[i]!=y.a[i])return x.a[i]<y.a[i];return false;}
 friend bool operator>(const U&x,const U&y){return y<x;}
 friend bool operator<=(const U&x,const U&y){return !(y<x);}
 friend bool operator>=(const U&x,const U&y){return !(x<y);}
 friend U operator+(const U&x,const U&y){U z;unsigned __int128 carry=0;for(int i=0;i<16;i++){carry+=(unsigned __int128)x.a[i]+y.a[i];z.a[i]=(uint64_t)carry;carry>>=64;}return z;}
 friend U operator-(const U&x,const U&y){U z;uint64_t borrow=0;for(int i=0;i<16;i++){uint64_t t=x.a[i]-y.a[i];uint64_t b=x.a[i]<y.a[i];z.a[i]=t-borrow;borrow=b|(t<borrow);}return z;}
 U&operator+=(const U&x){*this=*this+x;return *this;}
 friend U operator|(const U&x,const U&y){U z;for(int i=0;i<16;i++)z.a[i]=x.a[i]|y.a[i];return z;}
 U&operator|=(const U&x){*this=*this|x;return *this;}
 friend U operator<<(const U&x,int s){U z;if(s>=1024)return z;assert(s>=0);int w=s/64,r=s%64;for(int i=15;i>=w;i--){z.a[i]=x.a[i-w]<<r;if(r&&i>w)z.a[i]|=x.a[i-w-1]>>(64-r);}return z;}
 friend U operator>>(const U&x,int s){U z;if(s>=1024)return z;assert(s>=0);int w=s/64,r=s%64;for(int i=0;i+w<16;i++){z.a[i]=x.a[i+w]>>r;if(r&&i+w+1<16)z.a[i]|=x.a[i+w+1]<<(64-r);}return z;}
 friend U operator*(const U&x,uint32_t n){U z;unsigned __int128 carry=0;for(int i=0;i<16;i++){carry+=(unsigned __int128)x.a[i]*n;z.a[i]=(uint64_t)carry;carry>>=64;}return z;}
 friend U operator*(uint32_t n,const U&x){return x*n;}
 U div(uint32_t d,uint32_t*rem=nullptr)const{assert(d);U z;unsigned __int128 r=0;for(int i=15;i>=0;i--){r=(r<<64)|a[i];z.a[i]=(uint64_t)(r/d);r%=d;}if(rem)*rem=(uint32_t)r;return z;}
 friend U operator/(const U&x,uint32_t d){return x.div(d);}
 bool bit(int i)const{return (a[i/64]>>(i%64))&1;}
 void clip(){for(int i=10;i<16;i++)a[i]=0;} // low 640 bits
};
U ceilSmall(U x,uint32_t d){uint32_t r;U q=x.div(d,&r);return q+U(r!=0);}
U ceilShift(U x,int s){if(x.zero())return U(0);return ((x-U(1))>>s)+U(1);}
U parse(std::string s){U x;for(char c:s)x=x*10+U(c-'0');return x;}
std::string show(U x){if(x.zero())return"0";std::string s;while(!x.zero()){uint32_t r;x=x.div(10,&r);s.push_back('0'+r);}std::reverse(s.begin(),s.end());return s;}
std::ostream&operator<<(std::ostream&o,const U&x){return o<<show(x);}

constexpr int P=768,F=640,J=96,L=36;
const U Q=U(1)<<P;
struct State{
 std::array<U,J+1> sn{},tn{};
 std::array<U,L+1> sm{},tm{};
 U sbits=0,tbits=0;int sc=0,tc=0;long long ss=0,ts=0;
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
  for(int i=0;i<L;i++){mom[i]+=(mom[i+1]*uint32_t(start+i))<<e;mom[i].clip();}
  for(int i=0;i<jn;i++)norm[i]+=norm[i+1]>>e;
  if(ord){s.sc++;s.ss+=e;s.sbits|=U(1)<<e;}else{s.tc++;s.ts+=e;s.tbits|=U(1)<<e;}
 }
 U future(U base,int terminal,int left,int e){
  if(!left)return U(0);
  U num=base*2;
  if(left<=16){num=(num<<left)-num;return ceilShift(ceilSmall(num,terminal),e-1+left);}
  return ceilShift(ceilSmall(num,terminal),e-1);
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
  if(e>=F||nodes>=budget){open++;return;}
  int parity=(s.sm[0]-s.tm[0]).bit(e);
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
int main(int argc,char**argv){
 if(argc>1&&std::string(argv[1])=="--arithmetic"){
  std::string x,y;uint32_t n;int s;
  while(std::cin>>x>>y>>n>>s){U a=parse(x),b=parse(y);std::cout<<(a+b)<<" "<<(a-b)<<" "<<(a<<s)<<" "<<(a>>s)<<" "<<(a*n)<<" "<<(a/n)<<" "<<ceilSmall(a,n)<<" "<<ceilShift(a,s)<<" "<<(a<b)<<"\n";}
  return 0;
 }
 assert(37*38/2>=640);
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
