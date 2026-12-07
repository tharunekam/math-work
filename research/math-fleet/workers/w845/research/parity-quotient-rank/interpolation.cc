#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>
constexpr int P=1000003,G=43,HMAX=137,D=10;
using CA=std::array<int,HMAX+1>;
using Key=std::array<int,2*D+1>;
using U=std::uint64_t;
int norm(long long n){int a=n%P;return a<0?a+P:a;}
U mix(U h,int g){return (h^U(g+131))*0x9e3779b97f4a7c15ULL;}
struct Audit {
    int d,span;CA par{},rough{};std::array<int,P> inv{};
    std::array<std::unordered_set<U>,G+1> gates;
    std::unordered_map<U,std::vector<U>> goals;
    std::vector<bool> low;
    std::uint64_t considered=0,consistent=0,passed=0,nodes=0;
    int best=0;Key exemplar{};
    struct Hash{size_t operator()(const Key& k)const{U h=1;for(int x:k)h=mix(h,x);return h;}};
    std::unordered_set<Key,Hash> tested;
    Audit(int r,int s):d(r),span(s),low(1U<<19){
        par[0]=1;for(int w=1;w<=9;w++)for(int n=w;n<=span;n++)par[n]^=par[n-w];
        for(int n=1;n<=span;n++)rough[n]=std::gcd(n,210)==1;
        inv[1]=1;for(int i=2;i<P;i++)inv[i]=static_cast<long long>(P-P/i)*inv[P%i]%P;
        CA a{},g{};build(1,0,0,a,g);
        for(unsigned w=0;w<low.size();w++){
            U h=0;for(int n=1;n<=19;n++){a[n]=(w>>(n-1)&1U)?-1:1;int x=n*a[n];for(int i=1;i<n;i++)x-=a[i]*g[n-i];
                g[n]=norm(x);if(rough[n])h=mix(h,g[n]);}
            low[w]=gates[19].count(h);
        }
    }
    void build(int n,U hash,U bits,CA&a,CA&g){
        int z=0;for(int i=1;i<n;i++)z-=a[i]*g[n-i];
        for(int s=-par[n];s<=par[n];s+=2){
            a[n]=s;g[n]=norm(z+n*s);U h=rough[n]?mix(hash,g[n]):hash,mask=bits|(U(s<0)<<(n-1));
            if(rough[n]&&n>=19)gates[n].insert(h);
            if(n==G)goals[h].push_back(mask);else build(n+1,h,mask,a,g);
        }
    }
    int bm(const Key& l,std::array<int,2*D+2>& C){
        int m[D][D+1]={},pivot[D],r=0;
        for(int i=0;i<d;i++){
            int n=d+1+i;for(int j=1;j<=d;j++)m[i][j-1]=norm(l[n-j]);m[i][d]=norm(-l[n]);
        }
        for(int col=0;col<d;col++){
            int a=r;while(a<d&&!m[a][col])a++;if(a==d)continue;
            for(int j=col;j<=d;j++)std::swap(m[a][j],m[r][j]);
            int c=inv[m[r][col]];for(int j=col;j<=d;j++)m[r][j]=static_cast<long long>(m[r][j])*c%P;
            for(int i=0;i<d;i++)if(i!=r&&m[i][col]){
                int v=m[i][col];for(int j=col;j<=d;j++)m[i][j]=norm(m[i][j]-static_cast<long long>(v)*m[r][j]);
            }
            pivot[r++]=col;
        }
        for(int i=r;i<d;i++)if(m[i][d])return d+1;
        C[0]=1;for(int i=0;i<r;i++)C[pivot[i]+1]=m[i][d];return d;
    }
    void target(int n,const CA& host,CA&a,CA&g,const Key& key){
        ++nodes;int pre=0;for(int i=1;i<n;i++)pre-=a[i]*g[n-i];
        for(int s=-par[n];s<=par[n];s+=2){a[n]=s;g[n]=norm(pre+n*s);
            if(rough[n]&&g[n]!=host[n])continue;
            if(n>best){best=n;exemplar=key;}
            if(n<span)target(n+1,host,a,g,key);}
    }
    void candidate(U word){
        considered++;Key l{};l[0]=1;
        for(int j=1;j<=2*d;j++){
            int z=(word>>(2*j)&1)?-1:1;
            for(int k=1;k<=j;k++)z-=(word>>(2*k-1)&1U)?-l[j-k]:l[j-k];l[j]=z;
        }
        std::array<int,2*D+2> C{};int rank=bm(l,C);if(rank>d)return;
        ++consistent;
        // F_1 is equivalent at all rough sites to Q(x^2)+xP(x^2), where
        // L(t) = P(t)/Q(t), and Q is the Berlekamp--Massey recurrence polynomial.
        CA raw{},host{},a{},g{};raw[0]=1;for(int j=1;j<=rank;j++)raw[2*j]=C[j];
        for(int j=0;j<=rank;j++){long long u=l[j];for(int k=1;k<=j;k++)u+=static_cast<long long>(C[k])*l[j-k];raw[2*j+1]=norm(u);}
        U hash=0;for(int n=1;n<=span;n++){
            long long x=static_cast<long long>(n)*raw[n];
            for(int j=1;j<=std::min(n-1,2*rank+1);j++)x-=static_cast<long long>(raw[j])*host[n-j];
            host[n]=norm(x);
            if(rough[n]&&n<=G){hash=mix(hash,host[n]);if(n>=19&&!gates[n].count(hash))return;}
        }
        ++passed;if(!tested.insert(l).second)return;
        auto at=goals.find(hash);if(at==goals.end())return;
        for(U bits:at->second){
            bool good=true;for(int n=1;n<=G;n++){
                a[n]=par[n]*((bits>>(n-1))&1?-1:1);int u=n*a[n];
                for(int j=1;j<n;j++)u-=a[j]*g[n-j];g[n]=norm(u);
                if(rough[n]&&host[n]!=g[n]){good=false;break;}}
            if(good){best=std::max(best,G);target(G+1,host,a,g,l);}
        }
    }
    void words(int n,U initial,U hash,CA&a,CA&v){
        int z=0;for(int j=1;j<n;j++)z-=a[j]*v[n-j];
        for(int val=(n==1?1:-1);val<=1;val+=2){
            a[n]=val;v[n]=norm(z+n*val);
            U next=rough[n]?mix(hash,v[n]):hash;
            if(rough[n]&&n>=19&&!gates[n].count(next))continue;
            U w=initial|(U(val<0)<<(n-1));
            if(n==4*d+1)candidate(w);else words(n+1,w,next,a,v);
        }
    }
    void run(){
        CA a{},v{};words(1,0,0,a,v);
        std::cout<<"degree "<<d<<" horizon "<<span<<" first_words "<<considered<<" fitted "<<consistent
                 <<" pass43 "<<passed<<" distinct "<<tested.size()<<" visits "<<nodes<<" max "<<best<<"\n";
        for(int j=0;j<=2*d;j++)std::cout<<exemplar[j]<<" ";std::cout<<"\n";
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;int d=std::atoi(argv[1]),n=std::atoi(argv[2]);if(d<0||d>D||n<G||n>HMAX)return 2;
    Audit a(d,n);a.run();
}
