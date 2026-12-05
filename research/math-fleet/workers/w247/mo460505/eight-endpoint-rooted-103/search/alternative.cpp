#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <bitset>
#include <utility>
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
struct Cand{R r;unsigned short e[15],id[5];int n;};
static std::vector<Cand> cs;static std::vector<int> prim[210],secondary[2300],removed,solution;
static std::vector<unsigned char> valid;static int bs[210][6],w[210],nr,owner[67][67],pid[67][67],degree[67],weights[67][6],alive[210],cv[210];static std::vector<int> trail; static int reward=0; static int bestCovered=500,which=0;static long long visits=0,limit=0;
static int bound(int *c){return c[5]+c[4]+c[3]+(std::max(0,c[2]-c[3])+1)/2;}
bool bins(const Cand& c){bool ok=true;for(int i=0;i<c.n;i++){int z=c.id[i];for(int j=0;j<w[z];j++)weights[bs[z][j]][w[z]-1]--;}
 for(int x:c.r)if(bound(weights[x])+degree[x]+1>13){ok=false;break;}
 for(int i=0;i<c.n;i++){int z=c.id[i];for(int j=0;j<w[z];j++)weights[bs[z][j]][w[z]-1]++;}return ok;}
void trial(R q,int me){std::sort(q.begin(),q.end());Cand c;c.r=q;c.n=0;int ix=0;U mask=0;for(int x:q)mask|=U(1)<<x;
 for(int i=0;i<6;i++)for(int j=0;j<i;j++){int a=q[i],b=q[j];c.e[ix++]=pid[a][b];int z=owner[a][b];if(z<0)continue;if(z<me)return;bool had=false;for(int k=0;k<c.n;k++)if(c.id[k]==z)had=true;
 if(!had){for(int t=0;t<w[z];t++)if(!(mask&(U(1)<<bs[z][t])))return;if(c.n==5)return;c.id[c.n++]=z;}}
 if(!bins(c)||!local(q))return;
 for(int s=0;s<8;s++){int xs[6],d=0;for(int v:q)if(signs[s][v]>=0)xs[d++]=v;if(d==3&&M[s][xs[0]][xs[1]]!=xs[2])return;}
 int ci=cs.size();cs.push_back(c);for(int j=0;j<c.n;j++)prim[c.id[j]].push_back(ci);for(int e:c.e)secondary[e].push_back(ci);}
void plus(R q,int used,int start,int me){if(used==6){trial(q,me);return;}for(int x=start;x<=66-(5-used);x++){bool h=false;for(int i=0;i<w[me];i++)if(q[i]==x)h=true;if(h)continue;q[used]=x;plus(q,used+1,x+1,me);}}
void take(int id){trail.push_back(removed.size());const auto &c=cs[id];for(int x:c.r)degree[x]++;for(int i=0;i<c.n;i++){int z=c.id[i];cv[z]=1;for(int j=0;j<w[z];j++)weights[bs[z][j]][w[z]-1]--;}
 for(int e:c.e)for(int j:secondary[e])if(valid[j]){valid[j]=0;removed.push_back(j);for(int k=0;k<cs[j].n;k++)alive[cs[j].id[k]]--;}solution.push_back(id);}
void undo(int id,int keep){const auto &c=cs[id];while((int)removed.size()>keep){int j=removed.back();removed.pop_back();valid[j]=1;for(int k=0;k<cs[j].n;k++)alive[cs[j].id[k]]++;}
 for(int x:c.r)degree[x]--;for(int i=0;i<c.n;i++){int z=c.id[i];cv[z]=0;for(int j=0;j<w[z];j++)weights[bs[z][j]][w[z]-1]++;}solution.pop_back();trail.pop_back();}
void save(const char*f){FILE*out=fopen(f,"w");for(int id:solution){auto r=cs[id].r;for(int j=0;j<6;j++)fprintf(out,"%d%c",r[j],j==5?'\n':' ');}fclose(out);}
bool go(int left){if(left<bestCovered){bestCovered=left;printf("remaining %d rows %zu visits %lld\n",left,solution.size(),visits);fflush(stdout);save("best.txt");}if(!left)return true;if(++visits>limit)return false;
 int q=-1,mv=10000000,mw=0;for(int z=0;z<nr;z++)if(!cv[z]){if(alive[z]==0)return false;int r=rd(101);if(alive[z]<mv||(alive[z]==mv&&r>mw)){mv=alive[z];mw=r;q=z;}}
 std::vector<std::pair<int,int>> picks;for(int v:prim[q])if(valid[v]&&bins(cs[v])){int cost=rd(5000)+reward*cs[v].n;for(int x:cs[v].r)cost+=20*degree[x];picks.emplace_back(cost,v);}
 std::sort(picks.begin(),picks.end());int n=0;for(auto it:picks){if(++n>25||visits>limit)break;int v=it.second,b=removed.size();take(v);if(go(left-cs[v].n))return true;undo(v,b);}return false;}
int main(int argc,char**argv){
std::memset(signs,-1,sizeof signs);for(int s=0;s<8;s++)for(int&i:sec[s]){scanf("%d",&i);signs[s][std::abs(i)]=i<0;i=std::abs(i);}for(auto &l:tpl)for(int&i:l)scanf("%d",&i);
 for(int s=0;s<8;s++)for(auto t:tpl){int a=sec[s][t[0]],b=sec[s][t[1]],c=sec[s][t[2]];M[s][a][b]=M[s][b][a]=c;M[s][c][b]=M[s][b][c]=a;M[s][a][c]=M[s][c][a]=b;}
 int ne=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(i/2!=j/2)edges[i][j]=ne++;
 int num=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++){code[i][j][k]=++num;if(i/2==j/2||j/2==k/2)continue;int a=edges[i][j],b=edges[i][k],c=edges[j][k];loc[num]=(V(1)<<a)|(V(1)<<b)|(V(1)<<c);options[a].push_back(num);options[b].push_back(num);options[c].push_back(num);}
 std::memset(owner,-1,sizeof owner);int px=0;for(int i=1;i<=66;i++)for(int j=1;j<i;j++)pid[i][j]=pid[j][i]=px++;
 scanf("%d",&nr);for(int z=0;z<nr;z++){scanf("%d",&w[z]);for(int j=0;j<w[z];j++){scanf("%d",&bs[z][j]);weights[bs[z][j]][w[z]-1]++;for(int k=0;k<j;k++)owner[bs[z][j]][bs[z][k]]=owner[bs[z][k]][bs[z][j]]=z;}}
 for(int z=0;z<nr;z++){R q={};for(int i=0;i<w[z];i++)q[i]=bs[z][i];plus(q,w[z],1,z);}
 int zero=0,minopt=100000;for(int z=0;z<nr;z++){alive[z]=prim[z].size();if(!alive[z]){zero++;printf("no candidate for core %d size %d\n",z,w[z]);}minopt=std::min(minopt,alive[z]);}
 printf("138-core chart completion; candidate rows %zu; zero domains %d; smallest domain %d\n",cs.size(),zero,minopt);fflush(stdout);if(zero)return 1;
 valid.assign(cs.size(),1);int success=0;
 for(int h=0;h<300;h++){reward=(h%7-3)*800;rng^=V(h+1)*0xd132ac9ULL;limit=visits+3500;
 if(go(nr)){char file[128];sprintf(file,"hits/%04d.txt",h);save(file);printf("success %d rows %zu reward %d slot %d\n",++success,solution.size(),reward,h);fflush(stdout);
 while(!solution.empty())undo(solution.back(),trail.back());}}
}
