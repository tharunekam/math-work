#define main base_main
#include "coupled-base.cpp"
#undef main
Sig23 bruteBoard(B const& b){array<int,3>a{},c{};for(int x=0;x<S;x++)for(int y=0;y<S;y++)if(cell(b,x,y)){a[y%3]+=(x%2?-1:1);c[x%3]+=(y%2?-1:1);}return {a[0]-a[2],a[1]-a[2],c[0]-c[2],c[1]-c[2]};}
// Independent brute force: derive each label's step options by literal
// physical placement across all 36 residue origins and allowed rotations.
set<Sig23> physicalSteps(int n,int mask){set<Sig23> s;for(int rot=0;rot<2;rot++)if(mask&(1<<rot))for(int x=0;x<6;x++)for(int y=0;y<6;y++){
 array<int,3>a{},c{};for(int i=x;i<x+n+rot;i++)for(int j=y;j<y+n+1-rot;j++){a[j%3]+=(i%2?-1:1);c[i%3]+=(j%2?-1:1);}s.insert({a[0]-a[2],a[1]-a[2],c[0]-c[2],c[1]-c[2]});}return s;}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 map<pair<int,int>,set<Sig23>> step;for(int n=1;n<=52;n++)for(int mask=1;mask<=3;mask++)step[{n,mask}]=physicalSteps(n,mask);
 mt19937_64 g(202612090237ULL);long long comparisons=0,strict=0,positive=0;
 for(int q=0;q<1000;q++){
  int k=1+g()%6;labels.clear();U lo=0,hi=0,rem=bit(k)-1;set<Sig23> states{{0,0,0,0}};
  for(int i=0;i<k;i++){int n=1+g()%52;labels.push_back(n);int mask=1+g()%3;if(mask&1)lo|=bit(i);if(mask&2)hi|=bit(i);set<Sig23> next;for(auto t:states)for(auto s:step.at({n,mask})){auto u=t;for(int j=0;j<4;j++)u[j]+=s[j];next.insert(u);}states=move(next);}
  for(auto t:states){assert(coupled23(t,rem,lo,hi));++comparisons;}
  for(int i=0;i<300;i++){Sig23 t;for(int j=0;j<4;j++)t[j]=int(g()%(2*k+3))-k-1;bool got=coupled23(t,rem,lo,hi);assert(got==bool(states.count(t)));++comparisons;strict+=(!got&&feasible23(t,active23(rem)));}
 }
 for(int q=0;q<2000;q++){B b{};labels.clear();U rem=0,lo=0,hi=0;for(int i=0;i<8;i++){
  int n=1+g()%19;labels.push_back(n);if(g()%2==0)continue;rem|=bit(i);int rot=g()%2;int mask=(1<<rot)|(g()%2?3:0);if(mask&1)lo|=bit(i);if(mask&2)hi|=bit(i);int w=n+rot,h=n+1-rot;flip(b,{n,24*i+int(g()%3),int(g()%(S-h+1)),w,h});}
  auto t=bruteBoard(b);assert(t==board23(b));assert(coupled23(t,rem,lo,hi));assert(fusedOrientationLine(b,rem));assert(coupledLine(b,rem));++positive;
 }
 labels={1};assert(feasible23({0,0,1,0},1));assert(!coupled23({0,0,1,0},1,1,0));
 cout<<"step_inventories="<<step.size()<<" independent_oracle_points="<<comparisons<<" strict_controls="<<strict<<" positive_boards="<<positive<<"\n";
}
