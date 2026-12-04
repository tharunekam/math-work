#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Search r=4*q*t+1. A modular sieve only removes r divisible by a prime p
   that does not divide 2^(2*q)+1, plus the explicitly forbidden factor 5.
   No primality claim is made about a returned r. */
#define BLOCK 1000000ULL
#define SIEVE_LIMIT 10000

static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t result = 1;
    while (e) {
        if (e & 1) result = (__uint128_t)result * a % m;
        e >>= 1;
        if (e) a = (__uint128_t)a * a % m;
    }
    return result;
}

int main(int argc, char **argv) {
    if (argc != 4) return 64;
    uint64_t q = strtoull(argv[1], NULL, 10), first = strtoull(argv[2], NULL, 10);
    uint64_t stop = strtoull(argv[3], NULL, 10), scale = 4*q;
    if ((q != 9473 && q != 9497 && q != 9833) || first == 0 || first > stop ||
        stop > (UINT64_MAX-1)/scale) return 64;
    unsigned char composite[SIEVE_LIMIT+1] = {0};
    uint64_t primes[1300], residues[1300], nprimes=0;
    for (uint64_t p=2; p<=SIEVE_LIMIT; ++p) {
        if (composite[p]) continue;
        for (uint64_t j=p*p; j<=SIEVE_LIMIT; j+=p) composite[j]=1;
        uint64_t a=scale%p;
        if (a == 0 || (p != 5 && powmod(2, 2*q, p) == p-1)) continue;
        primes[nprimes]=p;
        residues[nprimes]=(p-1)*powmod(a,p-2,p)%p;
        ++nprimes;
    }
    unsigned char *skip=malloc(BLOCK);
    if (!skip) return 70;
    uint64_t tested=0;
    for (uint64_t lo=first; lo<=stop;) {
        uint64_t length=stop-lo+1 < BLOCK ? stop-lo+1 : BLOCK;
        memset(skip,0,length);
        for (uint64_t i=0; i<nprimes; ++i) {
            uint64_t p=primes[i], j=(residues[i]+p-lo%p)%p;
            for (;j<length;j+=p) skip[j]=1;
        }
        uint64_t residue=q%3 == 1 ? 1 : 2;
        uint64_t j=(residue+3-lo%3)%3;
        for (;j<length;j+=3) {
            if (skip[j]) continue;
            uint64_t t=lo+j, r=scale*t+1;
            if (r%3 != 2 || r%5 == 0) continue;
            ++tested;
            if (powmod(2,2*q,r) == r-1) {
                printf("{\"q\":%"PRIu64",\"r\":%"PRIu64",\"t\":%"PRIu64",\"tested_modular_candidates\":%"PRIu64"}\n",q,r,t,tested);
                fflush(stdout);free(skip);return 0;
            }
        }
        uint64_t checked_to=lo+length-1;
        if (checked_to%20000000 == 0 || checked_to == stop) {
            fprintf(stderr,"q=%"PRIu64" searched_t_through=%"PRIu64" modular_tests=%"PRIu64"\n",q,checked_to,tested);
            fflush(stderr);
        }
        lo+=length;
    }
    free(skip);
    printf("{\"q\":%"PRIu64",\"not_found\":true,\"t_first\":%"PRIu64",\"t_stop\":%"PRIu64",\"tested_modular_candidates\":%"PRIu64"}\n",q,first,stop,tested);
    return 2;
}
