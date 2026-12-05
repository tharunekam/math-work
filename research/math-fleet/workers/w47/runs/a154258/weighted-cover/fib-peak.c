#include <stdlib.h>
/* Largest number of index pairs with the same Fibonacci shift, over all cosets. */
int peak(const int *v,int T,int p,int g,int bound) {
    int *freq=calloc(p,sizeof(int)),*mark=calloc(p,sizeof(int));
    if (!freq || !mark) {free(freq);free(mark);return -1;}
    int best=0,stamp=0;
    for(int a=0;a<g;a++)for(int b=0;b<g;b++){
        ++stamp;
        for(int i=a;i<T;i+=g)for(int j=b;j<T;j+=g){
            int r=(v[i]+(long long)v[j]*v[j])%p;
            if(mark[r]!=stamp){mark[r]=stamp;freq[r]=0;}
            if(++freq[r]>best)best=freq[r];
            if(best==bound){free(freq);free(mark);return best;}
        }
    }
    free(freq);free(mark);return best;
}
