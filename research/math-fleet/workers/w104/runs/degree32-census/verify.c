/* Independent shift-and-reduce arithmetic in F2[x]/(x^32+x^7+x^5+x^3+x^2+x+1). */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
typedef uint32_t Word;
static Word multiply(Word a,Word b){
    Word out=0;
    while(b){
        if(b&1U)out^=a;
        b>>=1;
        Word carry=a>>31;
        a<<=1;
        if(carry)a^=175U;
    }
    return out;
}
static Word power(Word a,Word d){
    Word out=1;
    while(d){if(d&1U)out=multiply(out,a);d>>=1;if(d)a=multiply(a,a);}
    return out;
}
int main(int argc,char **argv){
    if(argc!=3)return 1;
    const Word order=UINT32_MAX;
    const Word primes[]={3,5,17,257,65537};
    if(power(2,order)!=1)return 2;
    for(size_t j=0;j<sizeof(primes)/sizeof(primes[0]);j++)if(power(2,order/primes[j])==1)return 3;
    FILE *keys=fopen(argv[1],"r"),*parts[8];char line[256];if(!keys)return 4;
    for(int j=0;j<8;j++){
        char path[4096];int n=snprintf(path,sizeof(path),"%s/witnesses-%d.csv",argv[2],j);
        if(n<0||(size_t)n>=sizeof(path))return 5;
        parts[j]=fopen(path,"r");
        if(!parts[j]||!fgets(line,sizeof(line),parts[j])||strcmp(line,"exponent,target,x0,x1,x2\n"))return 6;
    }
    unsigned count=0;Word prior=0,expected;
    while(fscanf(keys,"%"SCNu32,&expected)==1){
        if(!fgets(line,sizeof(line),parts[count%8]))return 7;
        Word d,y,x[3];int length=0;
        if(sscanf(line,"%"SCNu32",%"SCNu32",%"SCNu32",%"SCNu32",%"SCNu32"%n",&d,&y,&x[0],&x[1],&x[2],&length)!=5||strcmp(line+length,"\n")||
           d!=expected||d<=prior||d>=order||!(x[0]<x[1]&&x[1]<x[2])||((x[0]|x[1]|x[2])&1))return 8;
        if(power(y,65536)!=y)return 9;
        for(int j=0;j<3;j++)if((power(x[j],d)^power(x[j]^1U,d))!=y)return 10;
        prior=d;++count;
    }
    if(count!=16384)return 11;
    for(int j=0;j<8;j++){if(fgets(line,sizeof(line),parts[j]))return 12;fclose(parts[j]);}
    fclose(keys);printf("Verified %u original GF(2^32) exponents, %u separate input powers, every ground output, and all five primitive order divisors.\n",count,count*6);return 0;
}
