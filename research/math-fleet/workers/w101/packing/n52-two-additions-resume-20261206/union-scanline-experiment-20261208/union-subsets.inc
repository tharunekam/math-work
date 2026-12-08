// Experimental stronger exact relaxation: for any union of maximal free
// intervals on the same line, its total length is achievable using distinct labels.
// It does not assert that such independent subset witnesses are compatible.
bool unionSubsetsLine(const B& b,U rem) {
 const auto& d=cachedReach(rem);
 R ev{}; int starts[S+1], count=0;
 for(int y=0;y<S;y++) {
  if(y && b[y]==b[y-1]) continue;
  starts[count++]=y;
  bitset<S+1> u; u[0]=1; int start=-1;
  for(int k=0;k<4;k++) {
   U transitions=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
   ev[k]|=transitions;
   while(transitions) {
    int x=64*k+low(transitions); transitions &= transitions-1;
    if(x>S) break;
    if(start<0) start=x;
    else {u|=u<<(x-start); start=-1;}
   }
  }
  assert(start<0); if((u & ~d).any()) return false;
 }
 starts[count]=S;
 for(int k=0;k<4;k++) for(U m=ev[k];m;m&=m-1) {
  int q=low(m), x=64*k+q; if(x>=S) continue;
  bitset<S+1> u;u[0]=1;int run=0;
  for(int i=0;i<count;i++) {
   if(b[starts[i]][k]&bit(q)) run+=starts[i+1]-starts[i];
   else if(run) {u|=u<<run; run=0;}
  }
  if(run) u|=u<<run;
  if((u & ~d).any()) return false;
 }
 return true;
}
