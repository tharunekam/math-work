// Given the complete ghost difference g_C-g_A through H, reconstruct
// the eight signed rows of weights 2,...,9 over the prime field 65521.
struct Physical {
    static constexpr int maxH=137,prime=65521;
    int row[10][maxH+1]{},ghost[10][maxH+1]{},need[maxH+1]{};
    int ws[maxH+1][8]{},count[maxH+1]{},iv[maxH+1]{};
    std::vector<int> choices[9][9];
    long long work=0,limit;
    int H;
    int mod(long long v){int x=v%prime;return x<0?x+prime:x;}
    Physical(){
        iv[1]=1;for(int i=2;i<=maxH;i++){
            int next=1;while((static_cast<long long>(prime)*next+1)%i)++next;
            iv[i]=(static_cast<long long>(prime)*next+1)/i;
        }
        for(int n=1;n<=maxH;n++)for(int w=2;w<=9;w++)if(n%w==0)ws[n][count[n]++]=w;
        for(int d=0;d<=8;d++)for(int m=0;m<(1<<d);m++)choices[d][__builtin_popcount(m)].push_back(m);
        for(int w=2;w<=9;w++)row[w][0]=1;
    }
    int walk(int n){
        if(n>H)return 1;if(++work>limit)return -1;
        int d=count[n],base[8]{},z=need[n];
        for(int j=0;j<d;j++){
            int w=ws[n][j],m=n/w;
            for(int k=1;k<m;k++)base[j]-=row[w][k]*ghost[w][m-k];
            z-=w*base[j];
        }
        int signedSum=mod(static_cast<long long>(z)*iv[n]);
        if(signedSum>prime/2)signedSum-=prime;
        if(abs(signedSum)>d||(signedSum+d)%2)return 0;
        for(int bits:choices[d][(d+signedSum)/2]){
            for(int j=0;j<d;j++){
                int w=ws[n][j],m=n/w,sign=(bits>>j&1)?1:-1;
                row[w][m]=sign;ghost[w][m]=mod(base[j]+m*sign);
            }
            int result=walk(n+1);if(result)return result;
        }
        return 0;
    }
    int hit(const CA &first,const CA &target,int n,long long bound){
        work=0;limit=bound;H=n;
        for(int k=1;k<=n;k++)need[k]=mod(target[k]-first[k]);
        return walk(1);
    }
};
