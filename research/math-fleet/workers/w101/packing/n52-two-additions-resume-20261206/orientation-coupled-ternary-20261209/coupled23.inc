// Exact relaxed mixed-(2,3)/(3,2) test with per-label orientation masks.
// lo allows width n, hi allows width n+1.  Every active label has one
// odd width/height, contributing exactly one hexagon unit on that axis.
bool coupled23(Sig23 const& t,U rem,U lo,U hi){
 int hmin=0,hmax=0,r=0;
 for(U m=rem;m;m&=m-1){int i=low(m),n=labels[i],e=n+n%2;U b=bit(i);
  if(!((lo|hi)&b)) return false;
  if(e%3==0)continue;
  ++r; bool x=(n%2?lo:hi)&b,y=(n%2?hi:lo)&b;
  hmin+=!y;hmax+=x;
 }
 int dx=hexnorm(t[0],t[1]),dy=hexnorm(t[2],t[3]);
 int l=max(hmin,dx),u=min(hmax,r-dy);
 for(int h=l;h<=u;h++)if(!(dx==0&&h==1)&&!(dy==0&&r-h==1))return true;
 return false;
}
static U coupledChecks=0,coupledRejects=0;
bool coupledLine(B const& b,U rem){++coupledChecks;if(!coupled23(board23(b),rem,lastLo,lastHi)){++coupledRejects;return false;}return true;}
