#define main base_main
#include "geometry-base.cpp"
#undef main
// Independent all top/bottom row pairs and explicit per-cell intersection.
array<int,S+1> naive(const B& b,int x0,int y0,int w,int h){
 array<int,S+1> best{};
 for(int i=y0;i<y0+h;i++){
  vector<bool> ok(w,true);
  for(int j=i;j<y0+h;j++){
   int run=0;for(int x=0;x<w;x++){ok[x]=ok[x]&&cell(b,x+x0,j);run=ok[x]?run+1:0;best[j-i+1]=max(best[j-i+1],run);}
  }
 }
 return best;
}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082235ULL);int checks=0,positive=0,strict=0;
 for(int i=0;i<2000;i++){
  B b{};int w=1+g()%32,h=1+g()%32,x0=g()%(S-w+1),y0=g()%(S-h+1);
  if(i%2){for(int j=0;j<12;j++){int x=g()%w,y=g()%h,a=1+g()%(w-x),c=1+g()%(h-y);for(int u=y;u<y+c;u++)for(int v=x;v<x+a;v++)b[y0+u][(x0+v)/64]|=bit((x0+v)%64);}}
  else for(int y=0;y<h;y++)for(int x=0;x<w;x++)if(g()%4)b[y+y0][(x+x0)/64]|=bit((x+x0)%64);
  assert(geometryFrontier(b)==naive(b,x0,y0,w,h));checks++;
 }
 // Whole board and boundary cases, including x=63/64,127/128,191/192.
 for(int i=0;i<16;i++){
  B b{};for(int j=0;j<15;j++){int x=g()%S,y=g()%S,w=1+g()%(S-x),h=1+g()%(S-y);for(int u=y;u<y+h;u++)for(int v=x;v<x+w;v++)b[u][v/64]|=bit(v%64);}
  assert(geometryFrontier(b)==naive(b,0,0,S,S));checks++;
 }
 for(int s:{1,63,64,65,127,128,129,191,192,193,198}){auto b=square(s);auto f=geometryFrontier(b);for(int h=1;h<=S;h++)assert(f[h]==(h<=s?s:0));checks++;}
 for(int i=0;i<1000;i++){
  labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;B b{};
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,22*j+int(g()%5),int(g()%(S-h+1)),w,h});}
  auto req=orientationRequirements(b);assert(geometryOrientation(b,req,rem));assert(fusedOrientationLine(b,rem));positive++;
 }
 // Scanline and orientation sums alone cannot force physical fit: a
 // 2x2 square and two disjoint 1x2 strips admit all line-length requirements
 // with labels 1,2, but no 2x3 or 3x2 rectangle fits.
 labels={1,2};B b{};for(int y=0;y<2;y++)for(int x=0;x<2;x++)b[y][0]|=bit(x);
 for(int y=0;y<2;y++){b[y+4][0]|=bit(4);b[y+8][0]|=bit(8);}
 assert(orientationLine(b,3));assert(!geometryOrientation(b,orientationRequirements(b),3));strict++;
 cout<<"exact_frontier_controls="<<checks<<" positive_boards="<<positive<<" strict_examples="<<strict<<"\n";
}
