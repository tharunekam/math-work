/* Complete upper and lower bounds for the H4 small-cofactor sum on disjoint
   finite decimal windows. Counts divisors omitted by the exact q loop using a
   segmented prime sieve and a certified upper bound on residual factor count. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef struct {u128 sum; u64 rest, known; unsigned counts;} Index;
static unsigned leading[10000], padded[10000];
static u64 power64(unsigned base, unsigned e) {
    u64 r=1;
    while(e--) r*=base;
    return r;
}
static u64 digit_product(u64 n) {
    u64 r=1;
    while(n>=10000 && r) {
        r*=padded[n%10000];
        n/=10000;
    }
    return r*leading[n<10000?n:0];
}
static void number(u128 v) {
    char s[45]; size_t i=sizeof s; s[--i]=0;
    do {s[--i]=(char)('0'+v%10);v/=10;} while(v);
    fputs(s+i,stdout);
}
static unsigned arg(const char *s) {
    char *end; unsigned long n=strtoul(s,&end,10);
    if (!*s || *end || !n || n>1000000000u) exit(2);
    return (unsigned)n;
}
int main(int argc,char **argv) {
    if(argc!=5) return 2;
    unsigned k=arg(argv[1]),d=arg(argv[2]),B=arg(argv[3]),depth=arg(argv[4]);
    if(k<18||k>19||d>4||B>1000000||depth<3||depth>7) return 2;
    unsigned Q=(unsigned)power64(10,depth), cutoff=1000;
    u64 decade=power64(10,k),stride=power64(10,k-d),scale=power64(9,k);
    unsigned min_a=(unsigned)power64(10,d-1),max_a=(unsigned)power64(10,d);
    if(stride<=B) return 2;
    for(unsigned n=1;n<10000;n++) leading[n]=(n%10)*(n<10?1:leading[n/10]);
    leading[0]=1;
    for(unsigned n=1000;n<10000;n++) padded[n]=leading[n];
    unsigned char composite[1001]={0};
    for(unsigned p=2;p*p<=cutoff;p++) if(!composite[p])
        for(unsigned a=p*p;a<=cutoff;a+=p) composite[a]=1;
    Index *rows=calloc((size_t)B+1,sizeof *rows); if(!rows) return 2;
    u64 candidates=0,proved=0,unresolved=0,disproved=0,leader=0,upper_leader=0,terms=0;
    u128 largest_lower=0,largest_upper=0,limit=(u128)3757*scale/3000;
    u64 unit=power64(9,k-depth);
    for(unsigned a=min_a+1;a<=max_a;a++) {
        u64 center=(u64)a*stride;
        for(unsigned b=1;b<=B;b++) rows[b]=(Index){.rest=center-b,.known=1};
        for(unsigned q=1;q<=Q;q++) {
            unsigned first=(unsigned)(center%q);
            for(unsigned b=first?first:q;b<=B;b+=q) {
                rows[b].sum+=digit_product((center-b)/q);
                rows[b].counts++;
            }
        }
        for(unsigned p=2;p<=cutoff;p++) if(!composite[p]) {
            unsigned first=(unsigned)(center%p);
            for(unsigned b=first?first:p;b<=B;b+=p) {
                unsigned e=0;
                do {rows[b].rest/=p;e++;} while(rows[b].rest%p==0);
                rows[b].known*=e+1;
            }
        }
        for(unsigned b=1;b<=B;b++) {
            u64 n=center-b;
            if(n<decade/10 || n>=decade-2) continue;
            Index x=rows[b]; unsigned kmax=0;
            /* Every remaining prime exceeds cutoff. Therefore its total number
               of prime factors with multiplicity is at most floor_log(rest). */
            for(u64 bound=x.rest;bound>=cutoff+1;bound/=cutoff+1) ++kmax;
            u64 tau=(u64)x.known<<kmax;
            if(tau<x.counts) return 4;
            /* q>10^depth implies n/q<10^(k-depth), so each missing product
               is at most 9^(k-depth). The same cap covers q>=10^9 as well. */
            u128 upper=x.sum+(u128)(tau-x.counts)*unit;
            if(x.sum>largest_lower){largest_lower=x.sum;leader=n;}
            if(upper>largest_upper){largest_upper=upper;upper_leader=n;}
            ++candidates;terms+=x.counts;
            if (x.sum>limit) ++disproved;
            else if(upper<=limit) ++proved;
            else ++unresolved;
        }
    }
    printf("K=%u digits=%u offsets=%u cutoff=%u sieve=%u candidates=%llu pairs=%llu proved=%llu unresolved=%llu disproved=%llu\n", k,d,B,Q,cutoff,(unsigned long long)candidates,(unsigned long long)terms,(unsigned long long)proved,(unsigned long long)unresolved,(unsigned long long)disproved);
    printf("largest_lower n=%llu sum=",(unsigned long long)leader);number(largest_lower);
    printf("\nlargest_upper n=%llu sum=",(unsigned long long)upper_leader);number(largest_upper);
    printf("\nthreshold_floor=");number(limit);printf("\n");
    free(rows);return disproved?3:0;
}
