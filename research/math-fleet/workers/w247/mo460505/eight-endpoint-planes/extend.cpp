#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
#include <unordered_map>
using U=unsigned __int128;using R=std::array<unsigned char,6>;using V=unsigned long long;
static int sec[8][13],tpl[26][3],M[8][67][67],signs[8][67],code[12][12][12],edges[12][12];static V loc[221],all=(V(1)<<60)-1;static std::vector<int> options[60];static std::unordered_map<V,bool> cache;
static V rng=0xa293713c;unsigned rd(unsigned n){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng%n;}
bool exact(V remaining){if(!remaining)return true;int low=7,best=-1;V m=remaining;while(m){int k=__builtin_ctzll(m);m&=m-1;int n=0;for(int i:options[k])n+=((remaining&loc[i])==loc[i]);if(!n)return false;if(n<low){low=n;best=k;if(n==1)break;}}
 for(int i:options[best])if((remaining&loc[i])==loc[i]&&exact(remaining^loc[i]))return true;return false;}
bool local(const R&r){unsigned char cs[8];int n=0;
 for(int s=0;s<8;s++){int q[6],d=0;for(int j=0;j<6;j++)if(signs[s][r[j]]>=0)q[d++]=2*j+signs[s][r[j]];
 if(d>3||d==2)return false;if(d==3)cs[n++]=code[q[0]][q[1]][q[2]];}
 if(n<=1)return true;std::sort(cs,cs+n);V key=0,m=0;int w=0;
 for(int i=0;i<n;i++)if(!i||cs[i]!=cs[i-1]){V a=loc[cs[i]];if(a&m)return false;m|=a;key|=V(cs[i])<<(8*w++);}
 auto it=cache.find(key);if(it!=cache.end())return it->second;return cache[key]=exact(all^m);
}
static U pairused[67];static unsigned char degree[67];
static U bit(int x){return U(1)<<x;}static int cnt(U x){return __builtin_popcountll((V)x)+__builtin_popcountll((V)(x>>64));}
bool enter(R &row,int &n,int v){
 int start=n;for(int i=0;i<n;i++)if(row[i]==v)return true;
 if(n==6)return false;row[n++]=v;
 for(int pos=start;pos<n;pos++){int x=row[pos];for(int i=0;i<pos;i++){
   int y=row[i];if(pairused[x]&bit(y))return false;
   for(int s=0;s<8;s++)if(M[s][x][y]){int z=M[s][x][y];bool old=false;for(int j=0;j<n;j++)if(row[j]==z){old=true;break;}
      if(!old){if(n==6)return false;row[n++]=z;}}
 }}return true;}
void record(const R&r){for(int x:r){degree[x]++;for(int y:r)if(x!=y)pairused[x]|=bit(y);}}
bool sample(R &out){int n=0;R p={};U left=(U(1)<<67)-2;int u=1+rd(66);for(int k=0;k<2;k++){int v=1+rd(66);if(degree[v]<degree[u])u=v;}p[n++]=u;
 while(n<6){
   int avail[66],nc=0;for(int x=1;x<=66;x++){if(degree[x]>=13)continue;bool ok=true;for(int j=0;j<n;j++)if(x==p[j]||(pairused[x]&bit(p[j]))){ok=false;break;}if(ok)avail[nc++]=x;}
   bool added=false;while(nc){int j=rd(nc);R q=p;int w=n;if(enter(q,w,avail[j])){p=q;n=w;added=true;break;}avail[j]=avail[--nc];} if(!added)return false;}
 std::sort(p.begin(),p.end());if(!local(p))return false;out=p;return true;
}
static const R init[3]={{1,2,4,5,6,7},{1,3,8,9,10,11},{2,3,12,13,14,15}};
void dump(const std::vector<R>&best){FILE*f=fopen("root-best.new","w");for(auto r:best)for(int i=0;i<6;i++)fprintf(f,"%d%c",r[i],i==5?'\n':' ');fclose(f);std::rename("root-best.new","root-best.txt");}
int main(int argc,char**argv){std::memset(signs,-1,sizeof signs);for(int s=0;s<8;s++)for(int&i:sec[s]){scanf("%d",&i);signs[s][std::abs(i)]=i<0;i=std::abs(i);}for(auto &l:tpl)for(int&i:l)scanf("%d",&i);
 for(int s=0;s<8;s++)for(auto t:tpl){int a=sec[s][t[0]],b=sec[s][t[1]],c=sec[s][t[2]];M[s][a][b]=M[s][b][a]=c;M[s][c][b]=M[s][b][c]=a;M[s][a][c]=M[s][c][a]=b;}
 int ne=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(i/2!=j/2)edges[i][j]=ne++;
 int num=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++){code[i][j][k]=++num;if(i/2==j/2||j/2==k/2)continue;int a=edges[i][j],b=edges[i][k],c=edges[j][k];loc[num]=(V(1)<<a)|(V(1)<<b)|(V(1)<<c);options[a].push_back(num);options[b].push_back(num);options[c].push_back(num);}
 std::vector<R> best(init,init+3),cur=best;
 for(int turn=0;turn<(argc>1?atoi(argv[1]):1000);turn++){
  if(turn%15==0)cur=best;
  if(cur.size()>4){int n=(int)cur.size();for(int j=3;j<n;j++)std::swap(cur[j],cur[j+rd(n-j)]);int take=1+rd(std::min(n-3,2+turn%22));cur.resize(n-take);}
  std::memset(degree,0,sizeof degree);std::memset(pairused,0,sizeof pairused);for(auto r:cur)record(r);
  int miss=0;while(miss<2000){R r;if(sample(r)){cur.push_back(r);record(r);miss=0;}else miss++;}
  if(cur.size()>best.size()){best=cur;dump(best);printf("turn %d rooted %zu local types %zu\n",turn,best.size(),cache.size());fflush(stdout);}
 }
}
