#define main base_main
#include "fused-base.cpp"
#undef main
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082144ULL);int pass=0;
 for(int i=0;i<2000;i++){
  labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;B b{};
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,22*j+int(g()%5),int(g()%(S-h+1)),w,h});}
  if(i%2){for(int k=0;k<10;k++){int x=g()%S,y=g()%S;b[y][x/64]^=bit(x%64);}}
  bool a=orientationLine(b,rem),c=fusedOrientationLine(b,rem);assert(a==c);pass+=c;
 }
 cout<<"fused comparisons=2000 pass="<<pass<<" fail="<<2000-pass<<"\n";
}
