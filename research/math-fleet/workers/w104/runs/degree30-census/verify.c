/* Independent original-basis check of every numerical exclusion. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t W;
enum { Q=1u<<30,M=Q-1,P=Q+83 };
static W mul(W a,W b){W v=0;while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&Q)a^=P;}return v;}
static W power(W a,W d){W v=1;while(d){if(d&1)v=mul(v,a);d>>=1;if(d)a=mul(a,a);}return v;}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    FILE *keys=fopen(argv[1],"r"),*files[8];if(!keys)return 2;
    char line[256];
    for(int s=0;s<8;s++){
        char name[4096];int n=snprintf(name,sizeof(name),"%s/witnesses-%d.csv",argv[2],s);
        if(n<0||n>=(int)sizeof(name))return 3;
        files[s]=fopen(name,"r");
        if(!files[s]||!fgets(line,sizeof(line),files[s])||strcmp(line,"exponent,target,x0,x1,x2\n"))return 4;
    }
    W ingredient=1;
    for(W i=0;i<M;i++){ingredient<<=1;if(ingredient&Q)ingredient^=P;if(ingredient==1&&i+1!=M)return 5;}
    if(ingredient!=1)return 6;
    unsigned count=0;W expected,prior=0;
    while(fscanf(keys,"%u",&expected)==1){
        if(!fgets(line,sizeof(line),files[count%8]))return 7;
        W d,y,x0,x1,x2;int end=0;
        if(sscanf(line,"%u,%u,%u,%u,%u%n",&d,&y,&x0,&x1,&x2,&end)!=5||strcmp(line+end,"\n")
           ||d!=expected||d<=prior||d>=M||y>=Q||!(x0<x1&&x1<x2&&x2<Q)||((x0|x1|x2)&1))return 8;
        W pts[3]={x0,x1,x2};
        for(int k=0;k<3;k++)if((power(pts[k],d)^power(pts[k]^1,d))!=y)return 9;
        prior=d;++count;
    }
    if(count!=27217)return 10;
    for(int s=0;s<8;s++){if(fgets(line,sizeof(line),files[s]))return 11;fclose(files[s]);}
    fclose(keys);
    printf("Verified all %u original GF(2^30) exponents and %u separate input words. The defining polynomial is primitive.\n",count,6*count);
    return 0;
}
