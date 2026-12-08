// Additional exact necessary condition: the union of runs on a line
// must be attainable with each remaining label used at most once.
bool unionLine(const B& b,U rem) {
 const auto& d=cachedReach(rem);
 R ev{}; int starts[S+1], count=0;
 for(int y=0;y<S;y++) {
  if(y && b[y]==b[y-1]) continue;
  starts[count++]=y;
  int total=0; for(U word:b[y]) total+=pop(word);
  if(!d[total]) return false;
  for(int k=0;k<4;k++) ev[k]|=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
 }
 starts[count]=S;
 for(int k=0;k<4;k++) for(U m=ev[k];m;m&=m-1) {
  int q=low(m),x=64*k+q; if(x>=S)continue;
  int total=0; for(int i=0;i<count;i++) if(b[starts[i]][k]&bit(q))total+=starts[i+1]-starts[i];
  if(!d[total])return false;
 }
 return true;
}
