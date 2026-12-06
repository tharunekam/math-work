#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { labels = 64, fine_points = 4096, signatures = 483, classes = 41*107*55 };
const int primes[] = {3,7,23,47,769,1103,2207,3167,5,11,41,107};
static int fib[12][192], rows[fine_points][8], count[5][3167];
static uint32_t stripe3[labels][107], stripe5[labels][41], eligible5[labels][55];
static uint64_t possible[signatures][4], all_masks[classes];
static int phase[labels], base[2][signatures], projection[36][2], conditioned5[36][55];

static int shift(int p, int h, int g, int i, int j) {
    int y=fib[p][2*g+12*j];
    return (fib[p][2*h+12*i]+(int64_t)y*y)%primes[p];
}
static int cmp(const void* a, const void* b) {
    uint64_t x=*(const uint64_t*)a, y=*(const uint64_t*)b;
    return (x>y)-(x<y);
}
static void build(int parity) {
    memset(stripe3,0,sizeof stripe3);memset(stripe5,0,sizeof stripe5);
    memset(eligible5,0,sizeof eligible5);memset(possible,0,sizeof possible);
    int label=0, at=0;
    for(int h=0;h<6;h++)for(int g=0;g<6;g++) {
        if((! (h%3) && !(g%3))||((h%3!=0 && g%3!=0)!=parity))continue;
        for(int a=0;a<2;a++)for(int b=0;b<2;b++,label++) {
            phase[label]=6*h+g;
            for(int i=a;i<6;i+=2)for(int j=b;j<6;j+=2)
                stripe3[label][shift(11,h,g,i,j)]|=1u<<(3*(i%3)+j%3);
            for(int i=a;i<10;i+=2)for(int j=b;j<10;j+=2)
                stripe5[label][shift(10,h,g,i,j)]|=1u<<(5*(i%5)+j%5);
            for(int i=0;i<5;i++)for(int j=0;j<5;j++) {
                int u=shift(8,h,g,i,j),v=shift(9,h,g,i,j);
                for(int w=0;w<55;w++)if(w%5!=u && w%11!=v)eligible5[label][w]|=1u<<(i*5+j);
            }
            for(int s=0;s<signatures;s++)for(int k=0;k<4;k++) {
                int i=a+2*(k/2),j=b+2*(k%2);
                if(shift(0,h,g,i,j)!=s%3 && shift(1,h,g,i,j)!=s/3%7 && shift(2,h,g,i,j)!=s/21)
                    possible[s][k]|=UINT64_C(1)<<label;
            }
            for(int i=a;i<16;i+=2)for(int j=b;j<16;j+=2,at++)
                for(int p=0;p<8;p++)rows[at][p]=shift(p,h,g,i,j);
        }
    }
    if(at!=fine_points || label!=labels)exit(10);
}
static int fine_floor(uint64_t bad, int signature) {
    memset(count,0,sizeof count);int live=0,peak[5]={0};
    for(int n=0;n<fine_points;n++) {
        int* r=rows[n];
        if((bad>>(n/64)&1u) || r[0]==signature%3 || r[1]==signature/3%7 || r[2]==signature/21)continue;
        live++;
        for(int k=0;k<5;k++){int f=++count[k][r[k+3]];if(f>peak[k])peak[k]=f;}
    }
    for(int k=0;k<5;k++)live-=peak[k];
    return live;
}
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    FILE *a=fopen(argv[1],"r"),*b=fopen(argv[2],"r");if(!a||!b)return 3;
    for(int k=0;k<2;k++)for(int s=0;s<483;s++)if(fscanf(a,"%d",&base[k][s])!=1)return 4;
    for(int c=0;c<36;c++){for(int i=0;i<2;i++)if(fscanf(a,"%d",&projection[c][i])!=1)return 4;
        for(int w=0;w<55;w++)if(fscanf(b,"%d",&conditioned5[c][w])!=1)return 4;}
    fclose(a);fclose(b);
    for(int p=0;p<12;p++){fib[p][1]=1;for(int t=2;t<192;t++)fib[p][t]=(fib[p][t-1]+fib[p][t-2])%primes[p];}
    for(int k=0;k<2;k++) {
        build(k);int at=0;
        for(int r=0;r<107;r++)for(int v=0;v<41;v++)for(int w=0;w<55;w++) {
            uint64_t bad=0;
            for(int t=0;t<labels;t++) {
                int c=phase[t],x=projection[c][0]-__builtin_popcount(stripe3[t][r]),
                    y=conditioned5[c][w]-__builtin_popcount(stripe5[t][v]&eligible5[t][w]);
                if(x<2 || y<5)bad|=UINT64_C(1)<<t;
            }
            all_masks[at++]=bad;
        }
        if(at!=classes)return 5;
        qsort(all_masks,classes,sizeof(uint64_t),cmp);
        long long total=0,coarse=0,certified=0,uniq=0;
        for(int start=0;start<classes;) {
            int end=start+1;uint64_t bad=all_masks[start];
            while(end<classes && all_masks[end]==bad)end++;
            int n=end-start;uniq++;
            for(int s=0;s<signatures;s++) {
                int max=0;for(int j=0;j<4;j++)max+=__builtin_popcountll(possible[s][j]&bad);
                total+=n;if(max<base[k][s]){coarse+=n;certified+=n;}
                else if(fine_floor(bad,s)>=(k?580:584))certified+=n;
            }
            start=end;
        }
        printf("%d %lld %lld %lld %lld\n",k,uniq,coarse,certified,total);
    }
}
