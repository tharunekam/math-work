// Exact all-free rectangle dimension frontier via weighted row/column bands.
array<int,S+1> geometryFrontier(const B& b){
 array<int,S+1> best{},heights{};R ev{};int ys[S+1],ny=0,xs[S+1],nx=0;
 for(int y=0;y<S;y++)if(!y||b[y]!=b[y-1]){
  ys[ny++]=y;for(int k=0;k<4;k++)ev[k]|=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
 }
 ys[ny]=S;ev[0]|=1;
 for(int k=0;k<4;k++)for(U m=ev[k];m;m&=m-1){int x=64*k+low(m);if(x<S)xs[nx++]=x;}
 xs[nx]=S;
 for(int i=0;i<ny;i++){
  int dy=ys[i+1]-ys[i];pair<int,int> stack[S+1];int top=0;
  for(int j=0;j<=nx;j++){
   int h=0;if(j<nx){heights[j]=cell(b,xs[j],ys[i])?heights[j]+dy:0;h=heights[j];}
   int start=j;
   while(top&&stack[top-1].second>h){auto [l,v]=stack[--top];best[v]=max(best[v],xs[j]-xs[l]);start=l;}
   if(h&&(!top||stack[top-1].second<h))stack[top++]={start,h};
  }
 }
 for(int h=S-1;h>=1;h--)best[h]=max(best[h],best[h+1]);
 return best;
}
static U geometryRejects=0,geometryRemoved=0;
bool geometryOrientation(const B& b,const Req& req,U rem){
 auto best=geometryFrontier(b);U lo=rem,hi=rem;
 for(U m=rem;m;m&=m-1){int i=low(m),n=labels[i];if(best[n+1]<n)lo&=~bit(i);if(best[n]<n+1)hi&=~bit(i);}
 geometryRemoved+=pop(rem^lo)+pop(rem^hi);
 if((lo|hi)!=rem||!orientationClosureMasked(req,rem,lo,hi)){++geometryRejects;return false;}return true;
}
