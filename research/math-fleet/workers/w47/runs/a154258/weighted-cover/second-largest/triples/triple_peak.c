#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Inspect every orbit pair and every prime residue. Inputs are checked by Python. */
int triple_peak(const int* f, int n, int p, int g, int stride) {
    int* counts=calloc((size_t)p,sizeof(int));
    if(!counts)return -1;
    int peak=0;
    for(int first=0;first<g;++first){
        for(int second=0;second<g;++second){
            memset(counts,0,(size_t)p*sizeof(int));
            for(int s=first;s<n;s+=g){
                const int a=f[s], b=f[(s+stride)%n], c=f[(s+2*stride)%n];
                for(int t=second;t<n;t+=g){
                    const int base=f[t]*f[t]%p;
                    int hit=++counts[(a+base)%p]; if(hit>peak) peak=hit;
                    if(a!=b){hit=++counts[(b+base)%p];if(hit>peak)peak=hit;}
                    if(a!=c && b!=c){hit=++counts[(c+base)%p];if(hit>peak)peak=hit;}
                }
            }
        }
    }
    free(counts);
    return peak;
}
