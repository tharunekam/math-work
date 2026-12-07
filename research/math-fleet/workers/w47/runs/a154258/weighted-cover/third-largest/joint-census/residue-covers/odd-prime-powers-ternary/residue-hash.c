#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>

/* Upper-bound a residue class by its low-bit bucket after exact reduction modulo p. */
struct residue { mpz_t value; uint32_t low; };

static int compare_residues(const void *lhs, const void *rhs) {
    const struct residue *a=lhs, *b=rhs;
    return mpz_cmp(a->value,b->value);
}

static struct residue *columns(const mpz_t *fib, unsigned width, unsigned phase,
                               int square, const mpz_t p, uint32_t mask) {
    struct residue *row=malloc(width*sizeof(*row));
    if(!row) exit(2);
    for(unsigned i=0;i<width;i++) {
        mpz_init_set(row[i].value,fib[phase+6*i]);
        if(square) {
            mpz_mul(row[i].value,row[i].value,row[i].value);
            mpz_mod(row[i].value,row[i].value,p);
        }
        row[i].low=(uint32_t)mpz_get_ui(row[i].value)&mask;
    }
    qsort(row,width,sizeof(*row),compare_residues);
    return row;
}

static uint32_t phase_max(unsigned width, unsigned parity, unsigned bits, const mpz_t p) {
    uint32_t length=UINT32_C(1)<<bits, mask=length-1;
    uint32_t plow=(uint32_t)mpz_get_ui(p)&mask, result=0;
    if(mpz_cmp_ui(p,length)<0) length=(uint32_t)mpz_get_ui(p);
    uint32_t *bins=calloc(length,sizeof(*bins));
    mpz_t *fib=malloc(6*width*sizeof(*fib));
    if(!bins || !fib) exit(2);
    mpz_t cutoff;
    mpz_init(cutoff);
    for(unsigned i=0;i<6*width;i++) {
        mpz_init(fib[i]);
        if(i<2) mpz_set_ui(fib[i],i);
        else {mpz_add(fib[i],fib[i-1],fib[i-2]);mpz_mod(fib[i],fib[i],p);}
    }
    struct residue *xs[6],*ys[6];
    for(unsigned i=0;i<6;i++) {
        xs[i]=columns(fib,width,i,0,p,mask);
        ys[i]=columns(fib,width,i,1,p,mask);
    }
    const unsigned seeds[2][4][2]={{{0,2},{2,0},{0,4},{4,0}},{{2,2},{2,4},{4,2},{4,4}}};
    for(unsigned h=0;h<4;h++) for(unsigned t=0;t<4;t++) {
        const struct residue *x=xs[(seeds[parity][t][0]+3*(h/2))%6];
        const struct residue *y=ys[(seeds[parity][t][1]+3*(h%2))%6];
        unsigned split=width;
        for(unsigned i=0;i<width;i++) {
            mpz_sub(cutoff,p,x[i].value);
            while(split && mpz_cmp(y[split-1].value,cutoff)>=0) split--;
            for(unsigned j=0;j<split;j++) ++bins[(x[i].low+y[j].low)&mask];
            for(unsigned j=split;j<width;j++) ++bins[(x[i].low+y[j].low-plow)&mask];
        }
    }
    uint64_t total=0;
    for(uint32_t i=0;i<length;i++){total+=bins[i];if(bins[i]>result)result=bins[i];}
    if(total!=16ULL*width*width) exit(3);
    for(unsigned i=0;i<6;i++) {
        for(unsigned j=0;j<width;j++){mpz_clear(xs[i][j].value);mpz_clear(ys[i][j].value);}
        free(xs[i]);free(ys[i]);
    }
    for(unsigned i=0;i<6*width;i++) mpz_clear(fib[i]);
    free(fib);free(bins);mpz_clear(cutoff);
    return result;
}

int main(int argc,char **argv) {
    if(argc!=4) return 2;
    unsigned width=(unsigned)strtoul(argv[1],NULL,10), bits=(unsigned)strtoul(argv[2],NULL,10);
    if(width<1||width>8000||bits<4||bits>25) return 2;
    mpz_t p;mpz_init(p);
    if(mpz_set_str(p,argv[3],10)!=0||mpz_cmp_ui(p,2)<0) return 2;
    uint32_t even=phase_max(width,0,bits,p),odd=phase_max(width,1,bits,p);
    printf("%u %u %s %u %u\n",width,bits,argv[3],even,odd);
    mpz_clear(p);
    return 0;
}
