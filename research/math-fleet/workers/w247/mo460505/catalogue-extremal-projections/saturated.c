#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 Mask;
static Mask B[143],ten4[2000],ten6[12000];static uint32_t vs4[2000],vs6[12000];static int n4,n6;
static int owner[66][66],A[429][6],nbr[24][5],lbl[24][5],pts[13],common[4],p,q,d,threshold;
static unsigned long long sets,qual,cycles10,sets46;static FILE*out;
static Mask bit(int i){return (Mask)1<<i;}
static int pop(Mask m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
static int first(Mask m){return (uint64_t)m?__builtin_ctzll((uint64_t)m):64+__builtin_ctzll((uint64_t)(m>>64));}
static int cmp(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
static int findTriangle(unsigned*L,int h,int g[6][3]){
 int a=-1,b=-1,num=99;unsigned options=0;
 for(int i=0;i<13;i++)for(unsigned k=L[i]&(~0u<<(i+1));k;k&=k-1){int j=__builtin_ctz(k),n=__builtin_popcount(L[i]&L[j]);if(n<num){a=i;b=j;num=n;options=L[i]&L[j];}}
 if(a<0)return 1;
 for(;options;options&=options-1){int c=__builtin_ctz(options),x[3]={a,b,c};for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)L[x[i]]^=1u<<x[j];g[h][0]=pts[a];g[h][1]=pts[b];g[h][2]=pts[c];if(findTriangle(L,h+1,g))return 1;for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)L[x[i]]^=1u<<x[j];}
 return 0;
}
static void test(Mask m){
 int n=0;for(Mask z=m;z;z&=z-1)pts[n++]=first(z);assert(n==10);pts[10]=p;pts[11]=q;
 for(int v=0;v<4;v++){sets++;pts[12]=common[v];Mask S=m|bit(p)|bit(q)|bit(common[v]);unsigned leave[13]={0};int errors=0,ok=1;
  for(int j=1;j<13&&ok;j++)for(int i=0;i<j;i++){int hits=pop(S&B[owner[pts[i]][pts[j]]]);if(hits>3){ok=0;break;}if(hits==2){if(++errors>3*(26-threshold)){ok=0;break;}leave[i]|=1u<<j;leave[j]|=1u<<i;}}
  if(!ok)continue;assert(errors%3==0);int g[6][3],missing=errors/3;
  if(!findTriangle(leave,0,g)){
   if(threshold!=23||errors!=6)continue;
   int found=0;
   for(int i=0;i<13&&!found;i++)for(int j=0;j<i&&!found;j++)for(int k=0;k<j&&!found;k++){
    if(owner[pts[i]][pts[j]]!=owner[pts[i]][pts[k]])continue;
    unsigned trial[13];memcpy(trial,leave,sizeof trial);int v[3]={i,j,k};
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)trial[v[a]]|=1u<<v[b];
    if(findTriangle(trial,0,g)){found=1;missing=3;}
   }
   if(!found)continue;
  }
  qual++;fprintf(out,"%d %d",d,26-missing);for(int i=0;i<13;i++)fprintf(out," %d",pts[i]);for(int i=0;i<missing;i++)for(int j=0;j<3;j++)fprintf(out," %d",g[i][j]);fputc('\n',out);
 }
}
static void walk(int start,int current,int n,int target,uint32_t used,Mask points,int firstRight){
 if(n==target-1){if(current<firstRight)return;for(int j=0;j<5;j++)if(nbr[current][j]==start){Mask m=points|bit(lbl[current][j]);if(target==4){assert(n4<2000);vs4[n4]=used;ten4[n4++]=m;}else if(target==6){assert(n6<12000);vs6[n6]=used;ten6[n6++]=m;}else{cycles10++;test(m);}break;}return;}
 for(int i=0;i<5;i++){int next=nbr[current][i];if(used>>next&1)continue;if(next<12&&next<start)continue;walk(start,next,n+1,target,used|(1u<<next),points|bit(lbl[current][i]),n==0?next:firstRight);}
}
static void work(){
 int z=owner[p][q],gs[2][143],deg[24]={0},nc=0;
 for(int h=0;h<2;h++){int u=h?q:p,k=0;for(int j=0;j<143;j++){gs[h][j]=-1;if(j!=z&&(B[j]&bit(u)))gs[h][j]=k++ + 12*h;}assert(k==12);}
 for(int v=0;v<66;v++){if(B[z]&bit(v)){if(v!=p&&v!=q)common[nc++]=v;continue;}int a=gs[0][owner[p][v]],b=gs[1][owner[q][v]];assert(a>=0&&b>=0&&deg[a]<5&&deg[b]<5);nbr[a][deg[a]]=b;lbl[a][deg[a]++]=v;nbr[b][deg[b]]=a;lbl[b][deg[b]++]=v;}
 assert(nc==4);for(int i=0;i<24;i++)assert(deg[i]==5);n4=n6=0;
 for(int s=0;s<12;s++)for(int t=4;t<=10;t+=2)if(t!=8)walk(s,s,0,t,1u<<s,0,-1);
 for(int i=0;i<n4;i++)for(int j=0;j<n6;j++)if(!(vs4[i]&vs6[j])){sets46++;test(ten4[i]|ten6[j]);}
}
int main(int argc,char**argv){
 if(argc!=6)return 2;FILE*input=fopen(argv[1],"r"),*seeds=fopen(argv[2],"r");out=fopen(argv[3],"w");threshold=atoi(argv[4]);int which=atoi(argv[5]);assert(threshold>=21&&threshold<=25);
 for(int i=0;i<429;i++)for(int j=0;j<6;j++){assert(fscanf(input,"%d",&A[i][j])==1);--A[i][j];}
 int last=-1,se=0;while(fscanf(seeds,"%d%d%d",&d,&p,&q)==3){if(d!=which)continue;if(d!=last){last=d;memset(owner,-1,sizeof owner);for(int i=0;i<143;i++){B[i]=0;for(int j=0;j<6;j++){int x=A[143*d+i][j];B[i]|=bit(x);for(int k=0;k<j;k++){int y=A[143*d+i][k];assert(owner[x][y]<0);owner[x][y]=owner[y][x]=i;}}}}
  work();se++;if(se%10==0)fprintf(stderr,"design %d pairs %d candidate subsets %llu matches %llu\n",d+1,se,sets,qual);
 }
 printf("design %d representative-pairs %d ten-cycles %llu four-plus-six %llu tested %llu qualifying %llu\n",which+1,se,cycles10,sets46,sets,qual);fclose(out);return 0;
}
