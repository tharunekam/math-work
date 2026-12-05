#include <stdlib.h>
#include <string.h>
int five_peak(const int* f,int n,int p,int g,int stride){
    int *counts=calloc(p,sizeof(int));
    if(!counts)return -1;
    int best=0;
    for(int a=0;a<g;++a)for(int b=0;b<g;++b){
        memset(counts,0,p*sizeof(int));
        for(int s=a;s<n;s+=g){
            int distinct[5],length=0;
            for(int k=0;k<5;++k){
                int x=f[(s+k*stride)%n],j=0;
                while(j<length && distinct[j]!=x)++j;
                if(j==length)distinct[length++]=x;
            }
            for(int t=b;t<n;t+=g){
                int square=f[t]*f[t]%p;
                for(int k=0;k<length;++k){
                    int z=++counts[(distinct[k]+square)%p];
                    if(z>best)best=z;
                }
            }
        }
    }
    free(counts);return best;
}
