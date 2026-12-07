/* Check whether every one of the other 34 compulsory native marks can extend a
   selected pair of signed native rows from marks 19 and 29. Outputs a packed
   complete disposition per raw pair and the 34 positive witness IDs for each
   surviving pair. The target mark can choose its witness independently.

   Usage: path-19-29 ROWS CLAUSES UNARY FIRST19 PAST19 DISPOSITIONS WITNESSES
   FIRST19 and PAST19 are zero-based indices in the frozen sorted mark-19 bank.
   The output for each pair is one byte: 0 if either input row is intrinsically
   excluded; 1 if the parent pair is incompatible; 2+s for an exhausted mark s;
   255 if each other compulsory mark retains a witness. */
#define main native_arc_program
#include "native-arc-small.c"
#undef main

static int equal_signed_geometry(const Row *a, const Row *b) {
    for (int i=0; i<7; ++i)
        if (!has(b->keys,7,a->keys[i])) return 0;
    return 1;
}

static int geometrically_compatible(const Row *a, const Row *b) {
    int i=0, j=0, common=0;
    while (i<13 && j<13) {
        int x=a->axis[i], y=b->axis[j];
        if (x<y) { ++i; continue; }
        if (y<x) { ++j; continue; }
        ++common;
        if (common>1 || !small(a->shorts,4,x) || !small(b->shorts,4,x))
            return equal_signed_geometry(a,b);
        ++i; ++j;
    }
    for (int k=0; k<4; ++k)
        if (small(b->secants,b->nsec,a->shorts[k]) ||
            small(a->secants,a->nsec,b->shorts[k])) return 0;
    return 1;
}

/* Compile precisely the clauses partly occupied by P, a union of up to two
   signed rows. Then a previously admissible third row is forbidden if it
   covers an entire compiled remainder. */
static int prepare_combination(const int *keys, int number, int epoch) {
    remcount=0;
    for (int h=0; h<number; ++h) {
        for (int occurrence=lit_head[keys[h]]; occurrence; occurrence=occ_link[occurrence]) {
            int id=occ_clause[occurrence];
            if (seen[id]==epoch) continue;
            seen[id]=epoch;
            Clause *clause=&bank[id];
            int missing[W], size=0;
            for (int i=0; i<clause->n; ++i)
                if (!has(keys,number,clause->a[i])) missing[size++]=clause->a[i];
            if (size==0) return 0;
            if (size==1) { reject_epoch[missing[0]]=epoch; continue; }
            if (size>7) continue;
            Clause *r=&rem[++remcount];
            r->n=size;
            memcpy(r->a,missing,size*sizeof(int));
            int first=missing[0];
            if (rem_epoch[first]!=epoch) { rem_epoch[first]=epoch; rem_head[first]=0; }
            rem_next[remcount]=rem_head[first];
            rem_head[first]=remcount;
        }
    }
    return 1;
}
static int signed_extension(const Row *candidate, int epoch) {
    for (int i=0; i<7; ++i) {
        int key=candidate->keys[i];
        if (reject_epoch[key]==epoch) return 0;
        if (rem_epoch[key]!=epoch) continue;
        for (int k=rem_head[key]; k; k=rem_next[k]) {
            const Clause *c=&rem[k];
            int covered=1;
            for (int j=1; j<c->n; ++j) {
                if (!has(candidate->keys,7,c->a[j])) { covered=0; break; }
            }
            if (covered) return 0;
        }
    }
    return 1;
}

static int cross_secant[N], short_epoch;
static void mark_cross_secants(const Row *a, const Row *b) {
    ++short_epoch;
    for (int i=0; i<4; ++i) for (int j=0; j<4; ++j) {
        int x=a->shorts[i], y=b->shorts[j];
        if (x==y) continue;
        cross_secant[projective(sum(x,y))]=short_epoch;
        cross_secant[projective(sum(x,neg[y]))]=short_epoch;
    }
}
static int extends_both(const Row *a, const Row *b, const Row *third, int epoch) {
    if (!geometrically_compatible(a,third) || !geometrically_compatible(b,third)) return 0;
    for (int i=0; i<4; ++i)
        if (cross_secant[third->shorts[i]]==short_epoch) return 0;
    return signed_extension(third,epoch);
}

int main(int argc,char **argv) {
    if (argc!=8) die("supply rows, constraints, unary, first19, past19, dispositions, witnesses");
    for (int x=1; x<N; ++x) neg[x]=(3-x%3)%3+3*neg[x/3];
    native(argv[1]);
    read_bank(argv[2]);
    read_bank(argv[3]);
    int first=atoi(argv[4]),past=atoi(argv[5]),epoch=0;
    if (first<0 || first>=past || past>groupn[19]) die("invalid range");
    FILE *status=fopen(argv[6],"wb"), *witnesses=fopen(argv[7],"wb");
    if (!status || !witnesses) die("output file");
    for (int i=0; i<NR; ++i) live[i]=prepare_combination(row[i].keys,7,++epoch);
    long count[256]={0};
    for (int ia=first; ia<past; ++ia) {
        int aidx=group[19][ia];
        const Row *a=&row[aidx];
        for (int ib=0; ib<groupn[29]; ++ib) {
            int bidx=group[29][ib], code=0;
            const Row *b=&row[bidx];
            if (live[aidx] && live[bidx]) {
                code=1;
                if (geometrically_compatible(a,b)) {
                    int keys[14], n=7;
                    memcpy(keys,a->keys,7*sizeof(int));
                    for (int j=0; j<7; ++j)
                        if (!has(keys,n,b->keys[j])) keys[n++]=b->keys[j];
                    if (prepare_combination(keys,n,++epoch)) {
                        uint16_t choices[36];
                        choices[19]=a->id; choices[29]=b->id;
                        mark_cross_secants(a,b);
                        code=255;
                        for (int s=0; s<36; ++s) {
                            if (s==19 || s==29) continue;
                            int found=-1;
                            for (int t=0; t<groupn[s]; ++t) {
                                int idx=group[s][t];
                                if (live[idx] && extends_both(a,b,&row[idx],epoch)) {found=idx; break;}
                            }
                            if (found<0) { code=2+s; break; }
                            choices[s]=row[found].id;
                        }
                        if (code==255)
                            for (int s=0; s<36; ++s) put16(witnesses,choices[s]);
                    }
                }
            }
            ++count[code];
            fputc(code,status);
        }
    }
    if (fclose(status) || fclose(witnesses)) die("failed to close outputs");
    for (int i=0; i<256; ++i) if (count[i]) printf("%d %ld\n",i,count[i]);
    return 0;
}
