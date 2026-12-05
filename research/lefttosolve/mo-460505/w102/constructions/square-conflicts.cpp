// From one full set of row-block phases, derive clauses whose falsity forces
// a triangle hull to contain a certified 27-point plane and an outside point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
extern "C" int square_conflicts(const int* B,const int* O,uint64_t* output,int cap){
 short J[27][27]{}, src[27][27]{},hit[9][9][9]{};int idx[9][9];array<int,2> names[135];int n=0;
 for(int i=0;i<9;++i)for(int j=i;j<9;++j){idx[i][j]=idx[j][i]=n++;for(int t=0;t<3;++t)names[3*(n-1)+t]={i,j};}
 for(int i=0;i<27;++i)for(int j=0;j<27;++j){J[i][j]=-1;src[i][j]=-1;}
 for(int i=0;i<9;++i)for(int t=0;t<3;++t)for(int u=0;u<3;++u)J[3*i+t][3*i+u]=3*i+(6-t-u)%3;
 for(int l=0;l<36;++l){int a=B[3*l],b=B[3*l+1],c=B[3*l+2],p=O[l]/3,q=O[l]%3;
   for(int x:{a,b,c})for(int y:{a,b,c})for(int z:{a,b,c})if(x!=y&&x!=z&&y!=z)hit[x][y][z]=1;
   for(int t=0;t<3;++t){int tri[3]={3*a+t,3*b+(p+t)%3,3*c+(q+t)%3};
     for(int i=0;i<3;++i){int x=tri[i],y=tri[(i+1)%3],z=tri[(i+2)%3];
       J[x][y]=J[y][x]=z;src[x][y]=src[y][x]=l;}}
 }
 short square[135][135];Mask evidence[135][135];
 for(int i=0;i<135;++i)for(int j=0;j<135;++j){square[i][j]=-1;evidence[i][j]=0;
  if(i==j)continue;
  for(int a:names[i]){if(a!=names[j][0]&&a!=names[j][1])continue;
   int x=3*(names[i][0]+names[i][1]-a)+i%3,y=3*(names[j][0]+names[j][1]-a)+j%3,z=J[x][y];
   if(z<0)return -1;square[i][j]=3*idx[a][z/3]+z%3;
   if(src[x][y]>=0)evidence[i][j]=Mask(1)<<src[x][y];break;
  }
 }
 set<Mask> found;
 for(int a=0;a<9;++a)for(int b=a+1;b<9;++b)for(int c=b+1;c<9;++c)for(int tb=0;tb<3;++tb)for(int tc=0;tc<3;++tc){
   int qs[135],size=3;qs[0]=3*idx[a][b];qs[1]=3*idx[b][c]+tb;qs[2]=3*idx[a][c]+tc;
   bool have[135]{};Mask cost[135]{};int sc[9]{},star[9][4]{};
   for(int i=0;i<3;++i){int z=qs[i];have[z]=true;for(int v:names[z])star[v][sc[v]++]=z;}
   bool done=false;
   for(int i=0;i<size&&!done;++i)for(int j=0;j<i&&!done;++j){int x=qs[i],y=qs[j],z=square[x][y];
     if(z<0||have[z])continue;
     have[z]=true;qs[size++]=z;cost[z]=cost[x]|cost[y]|evidence[x][y];
     for(int h=0;h<2;++h){int v=names[z][h];if(h&&v==names[z][0])break;
       int nn=sc[v]++;star[v][nn]=z;if(nn<2)continue;
       Mask cert=0;for(int t=0;t<=nn;++t)cert|=cost[star[v][t]];
       if(nn==3){found.insert(cert);done=true;break;}
       int sub[3];for(int t=0;t<3;++t){int g=star[v][t];sub[t]=3*(names[g][0]+names[g][1]-v)+g%3;}
       if(J[sub[0]][sub[1]]==sub[2])continue;
       if(hit[sub[0]/3][sub[1]/3][sub[2]/3]){
         // This projected triple is present; record an actual lifted join fixing noncollinearity.
         Mask best=~Mask(0);int count=60;
         for(int t=0;t<3;++t){int l=src[sub[t]][sub[(t+1)%3]];Mask m=cert|(l<0?0:Mask(1)<<l);
           if(__builtin_popcountll(m)<count){count=__builtin_popcountll(m);best=m;}}
         cert=best;
       }else if(sub[0]/3==sub[1]/3&&sub[1]/3==sub[2]/3){return -2;}
       found.insert(cert);done=true;break;
     }
   }
 }
 vector<Mask> ordered(found.begin(),found.end());sort(ordered.begin(),ordered.end(),[](Mask a,Mask b){return __builtin_popcountll(a)<__builtin_popcountll(b);});
 int used=0;for(Mask m:ordered){bool redundant=false;for(int i=0;i<used;++i)if((output[i]&m)==output[i]){redundant=true;break;}
   if(!redundant){output[used++]=m;if(used==cap)break;}}
 return used;
}
