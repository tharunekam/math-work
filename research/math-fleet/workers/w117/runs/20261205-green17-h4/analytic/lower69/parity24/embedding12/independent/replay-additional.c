/* Compact independent unit replay on the original red-three and blue-seventeen progressions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NR 21460
#define NV 278
static int16_t rows[NR][17], occ[558][300];
static uint16_t rc[NR], nc[558];
static int nodeN, nforce[600], lits[600][278], pos[600], neg[600], branch[600];
static uint64_t branches, failed, contradictions, inspections;
static FILE *file;
static void die(const char *s){fprintf(stderr,"%s\n",s);exit(1);}
static int arg(void){int v=0;if(fscanf(file,"%d",&v)!=1)die("unexpected EOF");return v;}
static int key(int x){return 2*abs(x)+(x<0);}
typedef struct {int8_t colors[NV+1];} Board;
static void prepare(void){
 int count=0;
 for(int typ=0;typ<2;typ++){int n=typ?17:3;for(int d=1;(n-1)*d<278;d++)for(int a=0;a+(n-1)*d<278;a++){
  if(count>=NR)die("overrun rows");rc[count]=n;
  for(int j=0;j<n;j++){int l=(1+a+d*j)*(typ?1:-1),k=key(l);if(nc[k]>=300)die("overrun occurrences");rows[count][j]=l;occ[k][nc[k]++]=count;}
  count++;
 }}
 if(count!=NR)die("wrong original formula");
}
static int push(Board *b,int l,int *q,int *n){int x=abs(l),v=l>0?1:-1;if(x<1||x>NV)die("out of range");if(b->colors[x]==-v)return 0;if(!b->colors[x]){b->colors[x]=(int8_t)v;q[(*n)++]=l;}return 1;}
static int propagate(Board*b,int*q,int n){for(int h=0;h<n;h++){int k=key(-q[h]);
 for(int jj=0;jj<nc[k];jj++){int id=occ[k][jj],un=0,unit=0,sat=0;inspections++;
  for(int jj2=0;jj2<rc[id];jj2++){int l=rows[id][jj2],v=b->colors[abs(l)]*(l>0?1:-1);if(v>0){sat=1;break;}if(!v){unit=l;if(++un>1)break;}}
  if(sat||un>1)continue;if(!un){contradictions++;return 0;}if(!push(b,unit,q,&n))die("failed unit");
 }}return 1;}
static int with(Board*b,int x){int q[279],n=0;return push(b,x,q,&n)&&propagate(b,q,n);}
static int parse(void){int i=nodeN++;if(i>=600)die("overrun tree");int n=arg();if(n<0||n>278)die("invalid unit count");nforce[i]=n;
 for(int j=0;j<n;j++){int l=arg();if(!l||abs(l)>278)die("invalid forced literal");lits[i][j]=l;}
 int x=arg();if(x<0||x>278)die("invalid split index");branch[i]=x;if(x){pos[i]=parse();neg[i]=parse();}return i;}
static int check(Board b,int i){branches++;for(int j=0;j<nforce[i];j++){int l=lits[i][j],v=b.colors[abs(l)]*(l>0?1:-1);if(v==1)continue;if(v<0)return 0;Board other=b;if(with(&other,-l))return 0;failed++;if(!with(&b,l))return 1;}
 int x=branch[i];if(!x)return 0;if(b.colors[x])return check(b,b.colors[x]>0?pos[i]:neg[i]);Board other=b;return (!with(&b,x)||check(b,pos[i]))&&(!with(&other,-x)||check(other,neg[i]));}
int main(int argc,char**argv){if(argc!=3)return 1;int expected=atoi(argv[2]);if(expected!=4&&expected!=7256)return 1;file=fopen(argv[1],"r");if(!file)return 2;prepare();if(arg()!=expected)die("source count");
 for(int i=0;i<expected;i++){if(arg()!=i)die("index");int red[139]={0},prev=-1;for(int j=0;j<12;j++){int x=arg();if(x<=prev||x>138)die("invalid red positions");red[x]=1;prev=x;}
  nodeN=0;parse();Board b={{0}};int q[279],n=0;for(int j=0;j<139;j++)push(&b,(2*j+1)*(red[j]?1:-1),q,&n);
  if(propagate(&b,q,n)&&!check(b,0)){fprintf(stderr,"case %d did not replay\n",i);return 3;}
  if((i+1)%500==0||i+1==expected){printf("verified=%d tree_nodes=%llu failed_literals=%llu contradictions=%llu visited_rows=%llu\n",i+1,(unsigned long long)branches,(unsigned long long)failed,(unsigned long long)contradictions,(unsigned long long)inspections);fflush(stdout);}
 }
 int tail;if(fscanf(file,"%d",&tail)==1)die("trailing proof record");return 0;}
