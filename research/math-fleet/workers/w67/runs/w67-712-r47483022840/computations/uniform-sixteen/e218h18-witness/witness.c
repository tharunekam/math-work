/* An independently executable direction threshold on ordinary skeletons. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 16
#define SETS 256
typedef unsigned Bits;
static int n, bound, holes, forkbound;
static int numfork(int degree) {return degree*(degree-1)/2;}
static Bits full, graph[MAX][MAX], choices[MAX][SETS], allow[MAX], row[MAX];
static int lengths[MAX];
static Bits solution[MAX];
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
static int solve(int sum) {
    calls++;
    if (sum<bound) return 0;
    int forks=0;
    for(int i=0;i<n;i++) forks+=numfork(pop(row[i]));
    if (forks<forkbound) return 0;
    int best_i=-1, best_j=-1, gain=-1, matching=0, best_a=0, best_b=0, fork_loss=0;
    Bits best_r=0,best_s=0, matched=0;
    for (int i=0;i<n;i++) {
        Bits js=row[i] & ~((2u<<i)-1);
        for (; js; js &= js-1) {
            int j=first(js);
            if (!(row[j]>>i&1)) continue;
            Bits r=maximum(i,allow[i]&~(1u<<j)), s=maximum(j,allow[j]&~(1u<<i));
            int a=pop(row[i])-pop(r), b=pop(row[j])-pop(s);
            /* Pairwise vertex-disjoint forced conflicts independently cost a row unit. */
            Bits vertices=(1u<<i)|(1u<<j);
            if (a && b && !(matched&vertices)) {
                matching++; matched|=vertices;
                int ca=pop(row[i])-1, cb=pop(row[j])-1;
                fork_loss+=ca<cb?ca:cb;
                if (sum-matching < bound || forks-fork_loss < forkbound) return 0;
            }
            int score=(a&&b)*100+a+b;
            if (score>gain) {best_i=i; best_j=j; best_r=r; best_s=s; gain=score; best_a=a; best_b=b;}
        }
    }
    if (best_i<0) {memcpy(solution,row,sizeof row); return 1;}
    Bits bi=1u<<best_i, bj=1u<<best_j, old=row[best_i];
    allow[best_i]^=bj; row[best_i]=best_r;
    int yes=solve(sum-best_a);
    allow[best_i]^=bj; row[best_i]=old;
    if (yes) return 1;
    old=row[best_j]; allow[best_j]^=bi; row[best_j]=best_s;
    yes=solve(sum-best_b);
    allow[best_j]^=bi; row[best_j]=old;
    return yes;
}
int main(int argc,char **argv) {
    if (argc!=4) return 2;
    n=atoi(argv[1]);bound=atoi(argv[2]);holes=atoi(argv[3]);
    if (n<3 || n>16 || bound<0 || bound>n*(n-1)/2) return 2;
    full=(1u<<n)-1;
    char word[1024];
    while (fgets(word,sizeof(word),stdin)) {
        word[strcspn(word,"\r\n")]=0;
        if (!word[0]) continue;
        if (strlen(word)!=(size_t)n*(n-1)*(n-2)/6) return 3;
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) graph[i][j]=full & ~((1u<<i)|(1u<<j));
        int t=0,ordinary=0;
        for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) for (int k=j+1;k<n;k++,t++) {
            if(word[t]=='0') continue;
            if(word[t]!='1') return 3;
            ordinary++;
            graph[i][j]&=~(1u<<k); graph[i][k]&=~(1u<<j);
            graph[j][i]&=~(1u<<k); graph[j][k]&=~(1u<<i);
            graph[k][i]&=~(1u<<j); graph[k][j]&=~(1u<<i);
        }
        int sum=0; parents++; forkbound=t-ordinary-holes;
        for(int i=0;i<n;i++) {
            lengths[i]=0; allow[i]=full^(1u<<i);
            maximal(i,0,allow[i],0); row[i]=maximum(i,allow[i]); sum+=pop(row[i]);
        }
        if (solve(sum)) {
            printf("%s",word);
            for(int i=0;i<n;i++)printf(" %u",solution[i]);
            puts("");
            return ferror(stdout)?4:0;
        }
    }
    if (ferror(stdin) || ferror(stdout)) return 4;
    fprintf(stderr,"parents=%llu feasible=%llu calls=%llu\n",(unsigned long long)parents,
          (unsigned long long)feasible,(unsigned long long)calls);
    return 0;
}
