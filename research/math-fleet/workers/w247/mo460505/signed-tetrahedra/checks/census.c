#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* A point number is in 0..132. Zero is the common root. There are 66
   mandatory lines through it. Every other line belongs to its unique
   rooted direction block. */
static int third[133][133], owner[67][67], blocked[160], uses[160];
static int seen[133], epoch;
static int support[11], num, verts[14], left[14], right[14], groups[14];
static int histogram[15], score_counts[12];

static int close_three(int a, int b, int c, int restricted) {
    int n = 3;
    ++epoch;
    verts[0]=a; verts[1]=b; verts[2]=c; num=0;
    seen[a]=seen[b]=seen[c]=epoch;
    for (int i=1;i<n;i++) for(int j=0;j<i;j++) {
        int u=verts[i], v=verts[j], x=third[u][v];
        if(x<0 || seen[x]==epoch) continue;
        int id=-1;
        if(u && v && x) id=owner[(u+1)/2][(v+1)/2];
        if (restricted && id>=0 && blocked[id]) continue;
        verts[n]=x; left[n]=u;right[n]=v;groups[n]=id;
        if(id>=0 && uses[id]!=epoch) {uses[id]=epoch;support[num++]=id;}
        seen[x]=epoch;
        if(++n==14) return 14;
    }
    return n;
}

static void read_tables(const char *dir) {
    char path[2048];
    snprintf(path,sizeof path,"%s/directions.txt",dir);FILE *f=fopen(path,"r");if(!f)exit(2);
    memset(owner,-1,sizeof owner);int g[6],m=0;
    while(fscanf(f,"%d %d %d %d %d %d",g,g+1,g+2,g+3,g+4,g+5)==6) {
        for(int i=0;i<6;i++) for(int j=0;j<i;j++) {
            if(owner[g[i]][g[j]]!=-1)exit(3);
            owner[g[i]][g[j]]=owner[g[j]][g[i]]=m;
        } m++;
    }fclose(f);
    snprintf(path,sizeof path,"%s/ambient-lines.txt",dir);f=fopen(path,"r");if(!f)exit(4);
    memset(third,-1,sizeof third);int a,b,c,n=0;
    while(fscanf(f,"%d%d%d",&a,&b,&c)==3) {
        int p[3]={a,b,c};
        if(a<0||a>=b||b>=c||c>132)exit(5);
        if(a>0 && (owner[(a+1)/2][(b+1)/2]<0||owner[(a+1)/2][(b+1)/2]!=owner[(a+1)/2][(c+1)/2])) exit(6);
        for(int i=0;i<3;i++){int x=p[i],y=p[(i+1)%3],z=p[(i+2)%3];if(third[x][y]!=-1)exit(7);third[x][y]=third[y][x]=z;} n++;
    }fclose(f);if(n!=66+20*m)exit(8);printf("input %d %d\n",m,n);
}

int main(int argc,char **argv){
 if(argc!=2)return 1;
 read_tables(argv[1]);
 for(int a=0;a<133;a++)for(int b=a+1;b<133;b++)for(int c=b+1;c<133;c++){
     int n=close_three(a,b,c,0);histogram[n]++;if(n==14)score_counts[num]++;
 }
 printf("hulls");for(int i=3;i<=14;i++)printf(" %d:%d",i,histogram[i]);puts("");
 printf("support");for(int i=0;i<=11;i++)printf(" %d:%d",i,score_counts[i]);puts("");
 /* Greedy disjoint witness packing. After a witness, ban its rooted block
    labels (never the universal vertical lines) and start a new search on
    the other blocks. All appended lines for all prior witnesses then have
    disjoint nonvertical rooted supports. */
 for(int iter=0;iter<70;iter++){
   int best=12,aa=-1,bb=-1,cc=-1;
   for(int a=0;a<133;a++)for(int b=a+1;b<133;b++)for(int c=b+1;c<133;c++){
       if(close_three(a,b,c,1)==14 && num<best){best=num;aa=a;bb=b;cc=c;}
   }
   if(aa<0)break;
   close_three(aa,bb,cc,1);
   printf("witness %d %d %d %d",iter,aa,bb,cc);
   for(int i=3;i<14;i++)printf(" %d,%d,%d,%d",left[i],right[i],verts[i],groups[i]);
   puts("");fflush(stdout);
   for(int i=0;i<num;i++)blocked[support[i]]=1;
 }
 return 0;
}
