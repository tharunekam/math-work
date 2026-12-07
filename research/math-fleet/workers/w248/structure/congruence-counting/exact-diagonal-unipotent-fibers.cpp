#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Matrix { int a,b,c,d; };
static Matrix rotation(Matrix m){return {m.b,-m.a,m.d,-m.c};}
static Matrix shift(Matrix m,int e){return {m.a,m.b+e*m.a,m.c,m.d+e*m.c};}
struct Entry { int top,next; unsigned char depth; };
class BorelFibers {
    int n,cap,K;
    std::vector<int> heads,keys;
    std::vector<Entry> words;
    int mod(long long a) const {int s=int(a%n);return s<0?s+n:s;}
    int negative(int a) const {return a?n-a:0;}
    int rowKey(int a,int b,int &sign) const {
        int k=a*n+b,t=negative(a)*n+negative(b);
        sign=k<=t?1:-1;return std::min(k,t);
    }
    void add(Matrix m,int d){
        if(d>K)return;
        int sign;int key=rowKey(mod(m.c),mod(m.d),sign);
        if(heads[key]<0)keys.push_back(key);
        int top=mod(sign*m.a)*n+mod(sign*m.b);
        words.push_back({top,heads[key],(unsigned char)d});heads[key]=int(words.size())-1;
    }
    void visit(Matrix m,int r,int e){
        if(r>=K)return;
        auto b=shift(m,e),c=rotation(b);
        add(b,r+1);add(c,r+2);visit(b,r+1,e);
        if(r+2>K)return;
        auto x=shift(c,e),y=rotation(x);add(y,r+2);add(x,r+3);visit(y,r+2,-e);
    }
public:
    BorelFibers(int modulus,int radius):n(modulus),cap(radius),K((cap+1)/2){
        if(n<3||n>10000||K<2||K>30)throw std::runtime_error("outside supported bounds");
        int a=0,b=1;for(int i=0;i<K+4;i++){int t=a+b;a=b;b=t;}
        int count=2*a-6;heads.assign(n*n,-1);words.reserve(count);
        Matrix id{1,0,0,1};add(id,0);add(rotation(id),1);visit(id,0,1);visit(id,0,-1);
        if(int(words.size())!=count)throw std::runtime_error("integral half ball");
    }
    void fiber(int u,bool full) const {
        if(u<1||2*u>n||std::gcd(u,n)!=1)throw std::runtime_error("noncanonical unit");
        int iv=1;while((iv*u)%n!=1)++iv;
        std::vector<unsigned char> dist(n,255);
        std::int64_t pairs=0,sums=0;
        for(int r:keys){
            int ySign;int s=rowKey((u*(r/n))%n,(u*(r%n))%n,ySign);
            if(heads[s]<0)continue;
            for(int i=heads[r];i>=0;i=words[i].next){
                auto a=words[i];int x=a.top/n,y=a.top%n;
                for(int j=heads[s];j>=0;j=words[j].next){
                    auto b=words[j];unsigned char d=a.depth+b.depth;if(d>cap)continue;
                    ++pairs;int e=mod((long long)(iv*ySign)*((long long)y*(b.top/n)-(long long)x*(b.top%n)));
                    if(d<dist[e]){dist[e]=d;++sums;}
                }
            }
        }
        std::vector<int> hist(cap+2);int first=-1;
        for(int i=0;i<n;i++){if(dist[i]!=dist[negative(i)])throw std::runtime_error("reflection");
            hist[dist[i]==255?cap+1:dist[i]]++;if(first==-1&&dist[i]==255)first=i;}
        std::cout<<"{\"n\":"<<n<<",\"cap\":"<<cap<<",\"unit\":"<<u<<",\"halfRadius\":"<<K
            <<",\"halfwords\":"<<words.size()<<",\"primitiveRowBuckets\":"<<keys.size()<<",\"pairs\":"<<pairs
            <<",\"improvements\":"<<sums<<",\"firstBeyond\":"<<first<<",\"histogram\":[";
        for(size_t i=0;i<hist.size();i++){if(i)std::cout<<',';std::cout<<hist[i];}
        std::cout<<']';
        if(full){std::cout<<",\"distances\":[";for(int i=0;i<n;i++){if(i)std::cout<<',';if(dist[i]==255)std::cout<<"null";else std::cout<<int(dist[i]);}std::cout<<']';}
        std::cout<<"}\n"<<std::flush;
    }
};
int main(int argc,char**argv){
    if(argc<5)return 64;
    BorelFibers b(std::atoi(argv[1]),std::atoi(argv[2]));bool full=std::atoi(argv[3])!=0;
    for(int i=4;i<argc;i++)b.fiber(std::atoi(argv[i]),full);
}
