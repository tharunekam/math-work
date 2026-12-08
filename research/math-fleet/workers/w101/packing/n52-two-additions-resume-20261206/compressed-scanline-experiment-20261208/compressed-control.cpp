#define main base_main
#include "experimental-base.cpp"
#undef main
int main(){
 mt19937_64 g(202612081836ULL); int yes=0,no=0,tests=0;
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 for(int j=0;j<4000;j++){
  if(j%100==0) {labels.clear();for(int n=1;n<=17;n++)labels.push_back(n+g()%30);}
  B b=square(S); U rem=bit(labels.size())-1;
  for(int k=0;k<j%40;k++){int n=1+g()%52,w=n+g()%2,h=2*n+1-w; T t{n,int(g()%(S-w+1)),int(g()%(S-h+1)),w,h};if(fits(b,t))flip(b,t);}
  if(j%3==0)rem=g()&rem;
  if(j%7==0){ // arbitrary sparse rows, with repeated runs and word boundaries
   for(int y=0;y<S;y++) {if(y&&g()%3)b[y]=b[y-1];else for(int k=0;k<4;k++)b[y][k]=g();b[y][3]&=63;}
  }
  bool a=line(b,rem), z=fastline(b,rem), c=compressedLine(b,rem);assert(a==z&&z==c);(a?yes:no)++;tests++;
 }
 // Every possible contiguous interval on a row, including ends at word boundaries.
 labels={1,3,5,7,11,13,17,19,23,29,31,37,41,43,47,51,52}; U rem=bit(labels.size())-1;
 for(int x=0;x<S;x++)for(int e=x+1;e<=S;e++) {
  B b{};for(int t=x;t<e;t++)b[0][t/64]|=bit(t%64);bool a=line(b,rem), c=compressedLine(b,rem); assert(a==c);tests++;(a?yes:no)++;
 }
 cout<<"matched="<<tests<<" true="<<yes<<" false="<<no<<"\n";
}
