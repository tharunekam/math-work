/* An independently executable direction threshold on ordinary skeletons. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 18
#define SETS 512
typedef unsigned Bits;
static int n, bound;
static Bits full, graph[MAX][MAX], choices[MAX][SETS], allow[MAX], row[MAX];
static int lengths[MAX];
static uint64_t parents, feasible, calls;
static int pop(Bits m) {return __builtin_popcount(m);}
static int first(Bits m) {return __builtin_ctz(m);}

/* Enumerate maximal cliques of the complement of the ordinary vertex link.
   Any legal direction row is contained in one of these sets. */
static void maximal(int i, Bits used, Bits possible, Bits excluded) {
    if (!possible) {
        if (!excluded) {
            if (lengths[i] >= SETS) abort();
            choices[i][lengths[i]++] = used;
        }
        return;
    }
    int p = first(possible | excluded);
    Bits branches = possible & ~graph[i][p];
    while (branches) {
        Bits bit = branches & -branches;
        int j = first(bit);
        maximal(i, used|bit, possible & graph[i][j], excluded & graph[i][j]);
        possible ^= bit;
        excluded |= bit;
        branches ^= bit;
    }
}
static Bits maximum(int i, Bits permitted) {
    Bits best = 0;
    for (int j=0; j<lengths[i]; j++) {
        Bits candidate = choices[i][j] & permitted;
        if (pop(candidate)>pop(best)) best=candidate;
    }
    return best;
}
struct State {Bits must[MAX],free[MAX];};
static unsigned long long emitted;
static void require(struct State *s,int i,int j) {
    s->must[i]|=1u<<j;
    s->free[i]&=graph[i][j];
    s->free[j]&=~(1u<<i);
}
static void enumerate(const struct State *s) {
    calls++;
    Bits r[MAX], matched=0; int sum=0,rank=-1,x=-1,y=-1,cost=0;
    for(int i=0;i<n;i++){r[i]=s->must[i]|maximum(i,s->free[i]);sum+=pop(r[i]);}
    if(sum<bound)return;
    for(int i=0;i<n;i++)for(Bits t=r[i]&~((2u<<i)-1);t;t&=t-1) {
        int j=first(t);if(!(r[j]>>i&1))continue;
        int a=pop(r[i])-pop(s->must[i]|maximum(i,s->free[i]&~(1u<<j)));
        int b=pop(r[j])-pop(s->must[j]|maximum(j,s->free[j]&~(1u<<i)));
        Bits v=(1u<<i)|(1u<<j);
        if(a && b && !(v&matched)){matched|=v;if(sum-++cost<bound)return;}
        int score=100*(a&&b)+10*(a+b)+pop(r[i])+pop(r[j]);
        if(score>rank){x=i;y=j;rank=score;}
    }
    if(x>=0) {
        struct State child=*s;child.free[x]&=~(1u<<y);enumerate(&child);
        child=*s;require(&child,x,y);enumerate(&child);return;
    }
    /* On these certified parents the optimum is at most 108. */
    if(sum!=bound)abort();
    emitted++;printf("%llu",(unsigned long long)parents-1);
    for(int i=0;i<n;i++)printf(" %u",r[i]);putchar(10);
    /* Partition other assignments by their first different free arc. */
    struct State prefix=*s;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        if(!(prefix.free[i]>>j&1))continue;
        struct State other=prefix;
        if(r[i]>>j&1){other.free[i]&=~(1u<<j);require(&prefix,i,j);}
        else{require(&other,i,j);prefix.free[i]&=~(1u<<j);}
        enumerate(&other);
    }
}
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    n=atoi(argv[1]);bound=atoi(argv[2]);
    if (n<3 || n>18 || bound<0 || bound>n*(n-1)/2) return 2;
    full=(1u<<n)-1;
    char word[1024];
    while (fgets(word,sizeof(word),stdin)) {
        word[strcspn(word,"\r\n")]=0;
        if (!word[0]) continue;
        if (strlen(word)!=(size_t)n*(n-1)*(n-2)/6) return 3;
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) graph[i][j]=full & ~((1u<<i)|(1u<<j));
        int t=0;
        for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) for (int k=j+1;k<n;k++,t++) {
            if(word[t]=='0') continue;
            if(word[t]!='1') return 3;
            graph[i][j]&=~(1u<<k); graph[i][k]&=~(1u<<j);
            graph[j][i]&=~(1u<<k); graph[j][k]&=~(1u<<i);
            graph[k][i]&=~(1u<<j); graph[k][j]&=~(1u<<i);
        }
        int sum=0; parents++;
        for(int i=0;i<n;i++) {
            lengths[i]=0; allow[i]=full^(1u<<i);
            maximal(i,0,allow[i],0); row[i]=maximum(i,allow[i]); sum+=pop(row[i]);
        }
        struct State state={0};for(int i=0;i<n;i++)state.free[i]=allow[i];
        unsigned long long before=emitted;enumerate(&state);if(before<emitted)feasible++;
        fprintf(stderr,"%llu %llu %llu\n",(unsigned long long)parents-1,emitted-before,(unsigned long long)calls);
    }
    if (ferror(stdin) || ferror(stdout)) return 4;
    fprintf(stderr,"parents=%llu feasible=%llu calls=%llu\n",(unsigned long long)parents,
          (unsigned long long)feasible,(unsigned long long)calls);
    return 0;
}
