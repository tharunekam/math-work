#define main base_main
#include "mixed23-base.cpp"
#undef main
Sig23 brute(B const& b){array<int,3>a{},c{};for(int x=0;x<S;x++)for(int y=0;y<S;y++)if(cell(b,x,y)){a[y%3]+=(x%2?-1:1);c[x%3]+=(y%2?-1:1);}return {a[0]-a[2],a[1]-a[2],c[0]-c[2],c[1]-c[2]};}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 // Independently derive all step vectors by physical rectangle enumeration.
 set<Sig23> steps;int rectangles=0;
 for(int n=1;n<=52;n++){
  labels={n};set<Sig23> s;
  for(int x=0;x<6;x++)for(int y=0;y<6;y++)for(int r=0;r<2;r++){
   B b{};flip(b,{n,x,y,n+r,n+1-r});auto t=brute(b);assert(t==board23(b));s.insert(t);assert(feasible23(t,active23(1)));++rectangles;
  }
  if(active23(1)){if(steps.empty())steps=s;else assert(steps==s);assert(s.size()==12);}else assert((s==set<Sig23>{{0,0,0,0}}));
 }
 set<Sig23> states{{0,0,0,0}};long long comparisons=0;
 for(int r=0;r<=6;r++){
  for(int a=-r-1;a<=r+1;a++)for(int b=-r-1;b<=r+1;b++)for(int c=-r-1;c<=r+1;c++)for(int d=-r-1;d<=r+1;d++){
   Sig23 t{a,b,c,d};assert(feasible23(t,r)==bool(states.count(t)));++comparisons;
  }
  set<Sig23> next;for(auto t:states)for(auto s:steps){auto u=t;for(int k=0;k<4;k++)u[k]+=s[k];next.insert(u);}states=move(next);
 }
 mt19937_64 g(202612090140ULL);for(int i=0;i<2000;i++){
  B b{};labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%19);U rem=g()&255;
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;int x=24*j+int(g()%3),y=g()%(S-h+1);flip(b,{n,x,y,w,h});}
  assert(brute(b)==board23(b));assert(mixed23Line(b,rem));
 }
 assert(!feasible23({1,0,1,0},1));assert(!feasible23({0,0,0,0},1));
 cout<<"physical_rectangle_controls="<<rectangles<<" step_types="<<steps.size()<<" oracle_point_comparisons="<<comparisons<<" positive_boards=2000\n";
}
