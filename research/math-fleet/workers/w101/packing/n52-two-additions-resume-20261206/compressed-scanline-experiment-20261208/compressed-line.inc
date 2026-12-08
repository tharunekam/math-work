// Independent equivalent implementation of fastline. Experimental only.
// Input invariant: B represents a 198x198 board, padding bits zero.
static vector<int> cacheLabels;
static vector<bitset<S+1>> cacheReach;
static vector<unsigned char> cacheDone;
static const bitset<S+1>& cachedReach(U rem) {
 if (cacheLabels != labels || cacheReach.empty()) {
  cacheLabels=labels; cacheReach.assign(bit(labels.size()),{});
  cacheDone.assign(bit(labels.size()),0); cacheReach[0][0]=1; cacheDone[0]=1;
 }
 if (!cacheDone[rem]) {
  U p=rem&(rem-1); int n=labels[low(rem)];
  const auto& d=cachedReach(p); cacheReach[rem]=d|(d<<n)|(d<<(n+1)); cacheDone[rem]=1;
 }
 return cacheReach[rem];
}
bool compressedLine(const B& b,U rem) {
 const auto& d=cachedReach(rem);
 R ev{}; int starts[S+1], count=0;
 for(int y=0;y<S;y++) {
  if(y && b[y]==b[y-1]) continue;
  starts[count++]=y; int start=-1;
  for(int k=0;k<4;k++) {
   U transitions=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
   ev[k]|=transitions;
   while(transitions) {
    int x=64*k+low(transitions); transitions &= transitions-1;
    if(x>S) break;
    if(start<0) start=x;
    else {if(!d[x-start]) return false; start=-1;}
   }
  }
  // Valid padding makes the rightmost end transition at x=S observable.
  assert(start<0);
 }
 starts[count]=S;
 for(int k=0;k<4;k++) for(U m=ev[k];m;m&=m-1) {
  int q=low(m), x=64*k+q; if(x>=S) continue;
  int run=0;
  for(int i=0;i<count;i++) {
   if(b[starts[i]][k]&bit(q)) run+=starts[i+1]-starts[i];
   else if(run) {if(!d[run]) return false; run=0;}
  }
  if(run && !d[run]) return false;
 }
 return true;
}
