#define main base_main
#include "mod3-base.cpp"
#undef main
using Sig=array<int,4>;
Sig sig(Mat3 const& a){return {a[0][0]-a[0][2]-a[2][0]+a[2][2],a[0][1]-a[0][2]-a[2][1]+a[2][2],a[1][0]-a[1][2]-a[2][0]+a[2][2],a[1][1]-a[1][2]-a[2][1]+a[2][2]};}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 // Independent exact oracle by multiset addition of negative point masses.
 set<Sig> old{{0,0,0,0}};long long points=0,reachable=0;
 for(int r=0;r<=6;r++){
  for(int a=-r-1;a<=r+1;a++)for(int b=-r-1;b<=r+1;b++)for(int c=-r-1;c<=r+1;c++)for(int d=-r-1;d<=r+1;d++){
   Mat3 m{};m[0][0]=a;m[0][1]=b;m[1][0]=c;m[1][1]=d;bool ok=old.count({a,b,c,d});assert(reachable3(m,r)==ok);points++;reachable+=ok;
  }
  set<Sig> next;for(auto s:old)for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   Mat3 a{};a[i][j]=-1;auto t=sig(a);for(int k=0;k<4;k++)t[k]+=s[k];next.insert(t);
  }old=move(next);
 }
 mt19937_64 g(202612090033ULL);int positive=0,rects=0;
 for(int n=1;n<=52;n++)for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int rot=0;rot<2;rot++){
  B b{};flip(b,{n,x,y,n+rot,n+1-rot});auto m=board3(b);Mat3 a{};for(int i=x;i<x+n+rot;i++)for(int j=y;j<y+n+1-rot;j++)a[i%3][j%3]++;assert(a==m);assert(reachable3(m,n%3==1));rects++;
 }
 for(int i=0;i<2000;i++){
  B b{};labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%19);U rem=g()&255;Mat3 oracle{};
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;int x=24*j+int(g()%3),y=g()%(S-h+1);flip(b,{n,x,y,w,h});for(int a=x;a<x+w;a++)for(int z=y;z<y+h;z++)oracle[a%3][z%3]++;}
  assert(board3(b)==oracle);assert(mod3Line(b,rem));positive++;
 }
 // strict witness: 4x? compare basic area alone; one active label, two
 // cells in same residue, impossible mixed signature.
 Mat3 witness{};witness[0][0]=2;assert(!reachable3(witness,1));
 cout<<"oracle_points="<<points<<" reachable="<<reachable<<" rectangle_controls="<<rects<<" positive_boards="<<positive<<"\n";
}
