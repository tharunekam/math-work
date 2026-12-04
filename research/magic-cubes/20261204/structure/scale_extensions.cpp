#define main unused_variable_main
#include "../elliptic/variable.cpp"
#undef main
#include <fstream>

// Given a full positive 3x2 core, extend any vertical elliptic curve through
// its two known columns and ask whether the third row is also a cube.
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const int B=atoi(argv[2]),width=2*B+1;
    if(B<1||B>10000)return 2;
    vector<Mod> primes;
    for(int p=997;primes.size()<56;p+=3){
        bool prime=true;
        for(int k=2;k*k<=p;k++)if(p%k==0)prime=false;
        if(prime)primes.emplace_back(p);
    }
    ifstream inp(argv[1]);
    array<array<I,2>,3> rows;
    I cases=0,surv=0,cores=0;
    while(inp>>rows[0][0]>>rows[0][1]>>rows[1][0]>>rows[1][1]>>rows[2][0]>>rows[2][1]){
        ++cores;
        for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
            int k=3-i-j;
            vector<int> live;
            for(int n=-B;n<=B;n++)for(int m=-B;m<=B;m++)
                if(abs(n)+abs(m)>1)live.push_back((n+B)*width+(m+B));
            cases+=live.size();
            for(auto& f:primes){
                int a=f.m(rows[i][0]),b=f.m(rows[j][0]),c=f.m(rows[i][1]),d=f.m(rows[j][1]);
                int gap=f.m(f.cube(b)-f.cube(a));
                if(!gap)continue;
                int extra=f.m(f.cube(f.m(rows[k][0]))-f.cube(a));
                if(f.m(f.cube(d)-f.cube(c))!=gap)abort();
                Pt P=f.pairpt(a,b,gap),Q=f.pairpt(c,d,gap);
                vector<Pt> nP(width),mQ(width);
                for(int n=1;n<=B;n++){
                    nP[B+n]=f.plus(nP[B+n-1],P);nP[B-n]=f.neg(nP[B+n]);
                    mQ[B+n]=f.plus(mQ[B+n-1],Q);mQ[B-n]=f.neg(mQ[B+n]);
                }
                size_t out=0;
                for(int id:live){
                    Pt R=f.plus(nP[id/width],mQ[id%width]);
                    if(R.x<=0){live[out++]=id;continue;}
                    int low=f.div(R.y-36LL*gap,f.m(6*R.x));
                    if(f.iscube[f.m(f.cube(low)+extra)])live[out++]=id;
                }
                live.resize(out);
                if(live.empty())break;
            }
            for(int id:live)cout<<(cores-1)<<' '<<i<<' '<<j<<' '<<id/width-B<<' '<<id%width-B<<'\n';
            surv+=live.size();
        }
    }
    if(!inp.eof())return 3;
    cerr<<"cores "<<cores<<" radius "<<B<<" vectors "<<cases<<" modular_survivors "<<surv<<"\n";
}
