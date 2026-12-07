/* Enumerate all compulsory translated-plane equalities involving a newly positive point. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{N=2187,F=3481,U=N*F};
typedef struct{int next; unsigned short f,x;} Item;
static int field[81][81],negv[N],labels[N],lens[F];
static uint16_t pts[F][27];
static uint8_t before[U],current[U];
static uint32_t baseid[U];
static int32_t head[N*N];
static uint64_t seen[1<<20];
int add(int a,int b){return field[a%81][b%81]+81*field[a/81][b/81];}
int sub(int a,int b){return add(a,negv[b]);}
int axis(int a,int b){int d=sub(a,b);return d<negv[d]?d:negv[d];}
void exact(const char *p,void *v,size_t n){FILE*f=fopen(p,"rb");if(!f||fread(v,1,n,f)!=n||fgetc(f)!=EOF)exit(2);fclose(f);}
int u16(const unsigned char*p){return p[0]+256*p[1];}
int diffkey(int x,int y,int z){int a=sub(y,x),b=sub(z,x);return a<b?a*N+b:b*N+a;}
int fresh_relation(int f,int g,int shift){
 if(f>g){int t=f;f=g;g=t;shift=negv[shift];}else if(f==g&&shift>negv[shift])shift=negv[shift];
 uint64_t key=1+(uint64_t)(f*F+g)*N+shift;
 uint64_t h=(key*11400714819323198485ull)>>(64-20);
 for(int n=0;n<(1<<20);n++,h=(h+1)&((1<<20)-1)){if(seen[h]==key)return 0;if(!seen[h]){seen[h]=key;return 1;}}
 exit(5);
}
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;int exhaustive=(argc==6&&!strcmp(argv[5],"all"));if(argc==6&&!exhaustive)return 2;int left=atoi(argv[1]),right=atoi(argv[2]);
 for(int x=0;x<81;x++)for(int y=0;y<81;y++)for(int p=1;p<81;p*=3)field[x][y]+=(x/p+y/p)%3*p;
 for(int x=0;x<N;x++)negv[x]=add(x,x);
 exact(argv[3],current,sizeof current);exact("physical-6118.bin",before,sizeof before);exact("export.groups",baseid,sizeof baseid);
 for(int i=0;i<U;i++)if(current[i]==1){int f=i/N;if(lens[f]>=27)return 2;pts[f][lens[f]++]=i%N;}
 memset(labels,-1,sizeof labels);FILE* original=fopen("native-initial.txt","r");int d,t;while(fscanf(original,"%d %d",&d,&t)==2)labels[d]=t;fclose(original);
 FILE* bank=fopen("native.bin","rb");unsigned char row[55];int nr=0;
 while(fread(row,1,55,bank)==55){if(!((row[0]==19&&u16(row+1)==left)||(row[0]==33&&u16(row+1)==right)))continue;nr++;
  for(int j=3;j<55;j+=4){int a=u16(row+j),s=u16(row+j+2);if(labels[a]>=0&&labels[a]!=s)return 2;labels[a]=s;}}
 fclose(bank);if(nr!=2)return 2;
 size_t entries=0;for(int f=0;f<F;f++)entries+=lens[f]*(lens[f]-1)*(lens[f]-2)/2;
 Item *items=malloc(entries*sizeof(Item));if(!items)return 2;memset(head,-1,sizeof head);int next=0;
 for(int f=0;f<F;f++){int n=lens[f];for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){
  if(i==j||i==k)continue;int x=pts[f][i],key=diffkey(x,pts[f][j],pts[f][k]);items[next]=(Item){head[key],(unsigned short)f,(unsigned short)x};head[key]=next++;}}
 if((size_t)next!=entries)return 2;
 FILE*out=fopen(argv[4],"w");long long lookups=0,matched=0;int all=0,novel=0,bad=0;
 for(int f=0;f<F;f++){int n=lens[f];for(int i=0;i<n;i++){
  int x=pts[f][i];if(!exhaustive&&before[f*N+x]==1)continue;
  for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){
   if(i==j||i==k)continue;int key=diffkey(x,pts[f][j],pts[f][k]);lookups++;
   for(int h=head[key];h>=0;h=items[h].next){
    int g=items[h].f,shift=sub(x,items[h].x);if(f==g&&shift==0)continue;matched++;
    int q[27],ns=0;for(int a=0;a<n;a++)if(current[g*N+sub(pts[f][a],shift)]==1)q[ns++]=pts[f][a];if(ns<3)return 2;
    int reason=0,noncol_axis=-1;
    if(ns>=4)reason=4;else{
     int sum=add(q[0],add(q[1],q[2]));
     for(int a=0;a<3;a++){int dir=axis(q[a],q[(a+1)%3]);if(labels[dir]>=0&&labels[dir]!=sum){noncol_axis=dir;reason=3;break;}}
    }
    if(!reason||!fresh_relation(f,g,shift))continue;all++;int unequal=0,inside=0,outside=0,pole=-1;int union_size=n+lens[g]-ns;
    for(int a=0;a<N;a++){
     int b=sub(a,shift),u=f*N+a,v=g*N+b,old=baseid[u]!=baseid[v];unequal+=old;
     int l=current[u],r=current[v];if(l&&r&&l!=r&&pole<0)pole=a;
     if((l==1&&!r)||(r==1&&!l))inside++;
     if((l==2&&!r)||(r==2&&!l))outside++;
    }
    if(!unequal)continue;novel++;if(pole>=0||union_size>27)bad++;
    fprintf(out,"%d %d %d %d %d",f,g,shift,reason,noncol_axis);for(int a=0;a<reason;a++)fprintf(out," %d",q[a]);
    fprintf(out," | %d %d %d %d %d\n",unequal,inside,outside,pole,union_size);
   }
  }
 }}
 fclose(out);printf("triangle entries %zu fresh triples %lld matching origins %lld required equalities %d novel relative to original classes %d contradictions %d\n",entries,lookups,matched,all,novel,bad);
 return 0;
}
