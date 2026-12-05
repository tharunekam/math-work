#include <cstdint>
#include <cstdio>
#include <array>
#include <algorithm>
#include <vector>
#include <set>
struct F { int d[6]{},cx[15]{},size=0; };
int main(){
 int tri[20][3]{},pair[6][6]{},pq=0,tw=0;int id[6][6][6]{};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){pair[i][j]=pair[j][i]=pq++;for(int k=j+1;k<6;k++){
  auto&v=tri[tw];v[0]=i;v[1]=j;v[2]=k;id[i][j][k]=id[i][k][j]=id[j][i][k]=id[j][k][i]=id[k][i][j]=id[k][j][i]=tw++;}}
 std::vector<int> quads;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)for(int l=k+1;l<6;l++)quads.push_back((1<<id[i][j][k])|(1<<id[i][j][l])|(1<<id[i][k][l])|(1<<id[j][k][l]));
 std::vector<std::array<int,20>>per;std::array<int,6>pi{0,1,2,3,4,5};do{std::array<int,20>x;for(int k=0;k<20;k++)x[k]=1<<id[pi[tri[k][0]]][pi[tri[k][1]]][pi[tri[k][2]]];per.push_back(x);}while(std::next_permutation(pi.begin(),pi.end()));
 std::vector<unsigned char> seen(1<<20);std::vector<unsigned> bases;for(unsigned h=0;h<(1u<<20);h++){if(seen[h])continue;bool ok=1;for(auto q:quads)if(((int)h&q)==q){ok=0;break;}if(!ok)continue;bases.push_back(h);for(auto& p:per){unsigned y=0;for(unsigned a=h;a;a&=a-1)y|=p[__builtin_ctz(a)];seen[y]=1;}}
 struct Link{unsigned triangles=0;int degree[6]{},size=0;};std::vector<Link> links(1<<15);
 for(unsigned s=0;s<(1<<15);s++){auto &z=links[s];z.size=__builtin_popcount(s);for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(s>>pair[i][j]&1){z.degree[i]++;z.degree[j]++;}
  for(int e=0;e<20;e++){auto [i,j,k]=tri[e];if((s>>pair[i][j]&1)&&(s>>pair[i][k]&1)&&(s>>pair[j][k]&1))z.triangles|=1<<e;}}
 
 long long weights[60]{};for(auto &w:weights)if(scanf("%lld",&w)!=1)return 2;long long global=-9000000000000000000LL;unsigned long long ac=0,emit=0;
 for(auto h:bases){ long long best=-9000000000000000000LL;unsigned bests=0;std::array<int,60> bestc{};
  F f;for(int k=0;k<20;k++)if(h>>k&1){auto[a,b,c]=tri[k];f.d[a]++;f.d[b]++;f.d[c]++;f.size++;}
  auto edge=[&](int a,int b,int c){return int((h>>id[a][b][c])&1u);};
  for(unsigned s=0;s<(1u<<15);s++){auto&z=links[s];if(z.triangles&h)continue;ac++;
   uint64_t hash=(uint64_t(h)<<15)+s+0x9e3779b97f4a7c15ULL;hash=(hash^(hash>>30))*0xbf58476d1ce4e5b9ULL;hash=(hash^(hash>>27))*0x94d049bb133111ebULL;hash^=hash>>31;
   int mod=(f.size+z.size>=20?32:192);(void)mod;
   auto q=[&](int i,int j){return int((s>>pair[i][j])&1u);};
   std::array<int,60> coeff{};
   for(int v=0;v<6;v++)for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){
    if(v==a||v==b)continue;int F0=edge(v,a,b),qab=q(a,b),qroot=q(v,a)+q(v,b),flag=6*F0+3*qab+qroot;
    int outside[3],ix=0;for(int i=0;i<6;i++)if(i!=v&&i!=a&&i!=b)outside[ix++]=i;
    int c=outside[0],d=outside[1],e=outside[2],f3=edge(c,d,e),q2=q(c,d)+q(c,e)+q(d,e);
    int fr1=0,fab=0;for(auto w:outside){fr1+=edge(v,a,w)+edge(v,b,w);fab+=edge(a,b,w);}
    int f2=fr1+fab,f1=f.size-F0-f2-f3,qin=qab+qroot,qx=z.size-qin-q2,fr2=f.d[v]-fr1-F0,qr1=z.degree[v]-qroot;
    coeff[flag]+=F0+5*f2+35*f1+455*f3-472;
    coeff[12+flag]+=qin+5*qx+35*q2-102;
    coeff[24+flag]+=F0+qroot+5*(fr1+qr1)+35*fr2-90;
    coeff[36+flag]+=10-qab-F0-5*fab;
    coeff[48+flag]+=qroot+5*qr1-10;
   }
   long long score=0;for(int t=0;t<60;t++)score+=weights[t]*coeff[t];if(score>best){best=score;bests=s;bestc=coeff;}
  }
  if(best>global)global=best;
  if(best>=0){printf("%u %u",h,bests);for(auto x:bestc)printf(" %d",x);putchar('\n');emit++;}
 }
 fprintf(stderr,"maximum integer score %lld\\n",global);
 fprintf(stderr,"marked_configurations=%llu sampled=%llu\n",ac,emit);
}
