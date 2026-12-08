// Experimental relaxation: a label's orientation must be consistent across
// all horizontal and vertical line constraints. Omission is always allowed.
using Req = array<bitset<S+1>,2>;
static U orientationRejects=0, orientationRounds=0, orientationForced=0;
// Mask lo permits width n; hi permits width n+1. Axis 1 swaps lengths.
bitset<S+1> orientedReach(U lo,U hi,int axis){
 bitset<S+1> d;d[0]=1;
 for(U m=lo|hi;m;m&=m-1){int i=low(m),n=labels[i]; auto next=d;
  if(lo&bit(i))next|=d<<(n+axis);
  if(hi&bit(i))next|=d<<(n+1-axis);
  d=next;
 }
 return d;
}
bool orientationClosure(const Req& req,U rem){
 U lo=rem,hi=rem;
 while(true){
  ++orientationRounds;U newLo=lo,newHi=hi;
  for(int ax=0;ax<2;ax++){
   auto all=lo==rem&&hi==rem?cachedReach(rem):orientedReach(lo,hi,ax);
   if((req[ax]&~all).any())return false;
   for(U m=lo&hi;m;m&=m-1){int i=low(m),n=labels[i];U b=bit(i);
    auto rest=lo==rem&&hi==rem?cachedReach(rem^b):orientedReach(lo&~b,hi&~b,ax);
    if((req[ax]&~(rest|(rest<<(n+ax)))).any())newLo&=~b;
    if((req[ax]&~(rest|(rest<<(n+1-ax)))).any())newHi&=~b;
   }
  }
  if((newLo|newHi)!=rem)return false;
  if(newLo==lo&&newHi==hi)return true;
  orientationForced+=pop(lo^newLo)+pop(hi^newHi);
  lo=newLo;hi=newHi;
 }
}
Req orientationRequirements(const B& b){
 Req req{};req[0][0]=req[1][0]=1;R ev{};int starts[S+1],count=0;
 for(int y=0;y<S;y++){
  if(y&&b[y]==b[y-1])continue;
  starts[count++]=y;bitset<S+1> u;u[0]=1;int start=-1;
  for(int k=0;k<4;k++){
   U tr=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));ev[k]|=tr;
   while(tr){int x=64*k+low(tr);tr&=tr-1;if(x>S)break;if(start<0)start=x;else{u|=u<<(x-start);start=-1;}}
  }
  assert(start<0);req[0]|=u;
 }
 starts[count]=S;
 for(int k=0;k<4;k++)for(U m=ev[k];m;m&=m-1){int q=low(m),x=64*k+q;if(x>=S)continue;int run=0;bitset<S+1> u;u[0]=1;
  for(int i=0;i<count;i++){if(b[starts[i]][k]&bit(q))run+=starts[i+1]-starts[i];else if(run){u|=u<<run;run=0;}}
  if(run)u|=u<<run;req[1]|=u;
 }
 return req;
}
bool orientationLine(const B& b,U rem){
 if(!disjointLine(b,rem))return false;
 if(!orientationClosure(orientationRequirements(b),rem)){++orientationRejects;return false;}
 return true;
}
