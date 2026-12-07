/* For each native signed family, seek two forced inside points and a forced
 * outside third point. Test only the requested ledger and the literal native
 * bank. Output the first individual physical witness and every surviving row.
 * Families have the three directions +/-d, +/-(d+s), +/-(d-s).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { N=2187, F=3481, H=N*N, COUNT=F*N };
static uint8_t state[COUNT], observed[H], excluded[H];
static uint16_t ns[N], sums[N][N], plus[81][81], minus[N];
static uint32_t first[H];
int add(int x,int y){return plus[x%81][y%81]+81*plus[x/81][y/81];}
int rep(int x){return x<minus[x]?x:minus[x];}
int axis(int a,int b){return rep(add(a,minus[b]));}
int family(int d,int s){int a=rep(add(d,s)),b=rep(add(d,minus[s]));d=rep(d);if(a<d)d=a;if(b<d)d=b;return d*N+s;}
int u16(const unsigned char*r){return r[0]+256*r[1];}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 FILE*f=fopen(argv[1],"rb");if(!f||fread(state,1,COUNT,f)!=COUNT||fgetc(f)!=EOF)return 2;fclose(f);
 for(int a=0;a<81;a++)for(int b=0;b<81;b++)for(int k=1;k<81;k*=3)plus[a][b]+=(a/k+b/k)%3*k;
 for(int i=0;i<N;i++)minus[i]=add(i,i);
 FILE*bank=fopen("native.bin","rb");if(!bank)return 2;uint8_t row[55];
 while(fread(row,1,55,bank)==55){for(int j=3;j<55;j+=4){
   int d=u16(row+j),s=u16(row+j+2);int arms[]={rep(d),rep(add(d,s)),rep(add(d,minus[s]))};
   for(int k=0;k<3;k++){int a=arms[k];if(!a)return 2;if(!observed[a*N+s]){observed[a*N+s]=1;sums[a][ns[a]++]=s;}}
 }}
 FILE*out=fopen(argv[2],"w");if(!out)return 2;
 long long polls=0;int learned=0;
 for(int f=0;f<F;f++){
   int ins[27],n=0;for(int x=0;x<N;x++)if(state[f*N+x]==1){if(n==27)return 2;ins[n++]=x;}
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
     int x=ins[i],y=ins[j],d=axis(x,y),q=minus[add(x,y)];
     for(int k=0;k<ns[d];k++){int s=sums[d][k],z=add(s,q);polls++;
       if(state[f*N+z]!=2)continue;
       int h=family(d,s);if(!excluded[h]){excluded[h]=1;learned++;fprintf(out,"%d %d %d %d %d %d %d\n",h,f,x,y,z,d,s);}
     }
   }
 }
 if(fclose(out))return 2;
 FILE*rows=fopen(argv[3],"w");if(!rows)return 2;rewind(bank);long long keep=0,drop=0;
 while(fread(row,1,55,bank)==55){
   int m=row[0],idx=u16(row+1),w=-1;
   for(int j=3;j<55;j+=4){int h=family(u16(row+j),u16(row+j+2));if(excluded[h]){w=h;break;}}
   fprintf(rows,"%d %d %d\n",m,idx,w);if(w<0)keep++;else drop++;
 }
 fclose(bank);if(fclose(rows))return 2;
 printf("native signed tests %lld; excluded families %d; retained native rows %lld; excluded native rows %lld\n",polls,learned,keep,drop);return 0;
}