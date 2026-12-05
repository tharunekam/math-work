#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>

/* At the junction, the two fractional endpoint numerators modulo v^2 must
 * both have the same square class c. Determine their decimal digits by
 * independent long division and test complete agreement over the orbit. */
int main(int argc,char **argv){
    if(argc!=2)return 2;
    int V=atoi(argv[1]);if(V<1||V>2000)return 2;
    for(int v=1;v<=V;v+=2){
        if(v%5==0)continue;
        uint32_t m=(uint32_t)v*(uint32_t)v;
        for(int c=2;c<=5;c+=3){
            unsigned char *ok=calloc(m,1);if(!ok)return 1;
            for(uint64_t a=0;a<m;a++)ok[c*a*a%m]=1;
            uint64_t checked=0,matches=0;
            for(uint32_t r=1;r<m;r++){
                if(!ok[r]||9ULL*r%m==0)continue;
                checked++;
                uint32_t x=r,prev=(10-r%10)* (m%10==1?1:9)%10;
                /* m=v^2 for a unit modulo ten, so inverse(m) modulo 10 is m. */
                uint32_t last=prev; uint64_t prefix=0,power=1;
                while(power<=m){uint32_t ch=(10*x)/m;x=(10*x)%m;
                    prefix=prefix*10+(uint32_t)abs((int)ch-(int)prev);power*=10;prev=ch;}
                uint32_t e=(uint32_t)((m*prefix+power-1)/power);
                if(e>m*(prefix+1)/power||!ok[e%m])continue;
                uint32_t y=e%m; x=r;prev=last;int agree=1;unsigned size=0;
                do {uint32_t ch=(10*x)/m; x=10*x%m;
                    uint32_t d=e==m?9:(10*y)/m; y=10*y%m;size++;
                    if((uint32_t)abs((int)ch-(int)prev)!=d){agree=0;break;}prev=ch;
                }while(x!=r||y!=e%m);
                if(agree){if(prev!=last)return 3;matches++;printf("nonconstant %d %d %u %u %u\n",v,c,r,e,size);}
            }
            printf("checked %d %d %" PRIu64 " %" PRIu64 "\n",v,c,checked,matches);free(ok);
        }
    }
    return 0;
}
