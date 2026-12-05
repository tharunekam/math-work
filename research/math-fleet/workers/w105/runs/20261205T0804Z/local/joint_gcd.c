#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>

/* For two bases, gcd(product_{odd j<=T}(base_1^j-1),
   product_{odd j<=T}(base_2^j-1)) has precisely all primes with both
   (odd) orders at most T. Balanced products keep the calculation fast. */
static void product(mpz_t out, const mpz_t base, unsigned lo, unsigned hi) {
    if (hi-lo == 1) {
        mpz_pow_ui(out,base,2*lo+1);
        mpz_sub_ui(out,out,1);
        return;
    }
    unsigned mid=lo+(hi-lo)/2;
    mpz_t right;
    mpz_init(right);
    product(out,base,lo,mid);
    product(right,base,mid,hi);
    mpz_mul(out,out,right);
    mpz_clear(right);
}

int main(int argc,char **argv) {
    if (argc<3) return 1;
    unsigned T=strtoul(argv[1],NULL,10), limit=strtoul(argv[2],NULL,10);
    if (T<1 || T>100000 || limit<7 || limit>100000000) return 2;
    mpz_t a,b,u,v,g,f;
    mpz_inits(a,b,u,v,g,f,NULL);
    mpz_set_ui(a,9); mpz_ui_pow_ui(b,25,9);
    product(u,a,0,(T+1)/2); product(v,b,0,(T+1)/2);
    mpz_gcd(g,u,v);
    unsigned char *comp=calloc(limit+1,1);
    if (!comp) return 3;
    for (unsigned p=2;p<=limit && mpz_cmp_ui(g,1)>0;p++) {
        if(comp[p]) continue;
        if (p<=limit/p) for(unsigned j=p*p;j<=limit;j+=p) comp[j]=1;
        if (mpz_divisible_ui_p(g,p)) {
            mpz_set_ui(f,p);mpz_remove(g,g,f);
            printf("%u\n",p);
        }
    }
    if(mpz_cmp_ui(g,1)) {gmp_fprintf(stderr,"unsplit remainder %Zd\n",g);return 4;}
    free(comp);mpz_clears(a,b,u,v,g,f,NULL);return 0;
}
