#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using Key=std::uint64_t;
using Matrix=std::array<int,4>;
static int mod(int x,int n){int s=x%n;return s<0?s+n:s;}
static Matrix turn(Matrix x){return {x[1],-x[0],x[3],-x[2]};}
static Matrix shift(Matrix x,int e){return {x[0],x[1]+e*x[0],x[2],x[3]+e*x[2]};}
static Key pack(Matrix x){return Key(x[0])|(Key(x[1])<<12)|(Key(x[2])<<24)|(Key(x[3])<<36);}
static Matrix unpack(Key a){return {int(a&4095),int((a>>12)&4095),int((a>>24)&4095),int((a>>36)&4095)};}
static Key order(int n){Key z=Key(n)*n*n;int x=n;for(int p=2;p<=x;p++)if(x%p==0){z=z/(p*p)*(p*p-1);while(x%p==0)x/=p;}return z;}
struct Word{Key projected,original;};
class Kernel {
    int n,m,cap,K;
    std::vector<Word> words;
    std::unordered_map<Key,int> distances;
    std::int64_t pairs=0,buckets=0;
    void add(Matrix x,int d){
        if(d>K)return;
        Matrix a,b;for(int i=0;i<4;i++){a[i]=mod(x[i],m);b[i]=mod(-x[i],m);}
        bool negate=pack(b)<pack(a);
        for(int i=0;i<4;i++)x[i]=mod(negate?-x[i]:x[i],n);
        words.push_back({negate?pack(b):pack(a),pack(x)|(Key(d)<<48)});
    }
    void visit(Matrix a,int h,int e){
        if(h>=K)return;
        auto b=shift(a,e),c=turn(b);add(b,h+1);add(c,h+2);visit(b,h+1,e);
        if(h+2>K)return;
        auto x=shift(c,e),y=turn(x);add(y,h+2);add(x,h+3);visit(y,h+2,-e);
    }
    void put(Matrix a,int d){auto key=pack(a);auto it=distances.find(key);
        if(it==distances.end())distances.emplace(key,d);else it->second=std::min(it->second,d);}
public:
    Kernel(int N,int M,int C):n(N),m(M),cap(C),K((C+1)/2){
        if(n<4||n>4095||m<=2||n%m||m>=n||n/m>80||K<2||K>30)throw std::runtime_error("out of range");
        int a=0,b=1;for(int i=0;i<K+4;i++){int t=a+b;a=b;b=t;}int k=2*a-6;words.reserve(k);
        Matrix I{1,0,0,1};add(I,0);add(turn(I),1);visit(I,0,1);visit(I,0,-1);
        if(int(words.size())!=k)throw std::runtime_error("half ball size");
        std::sort(words.begin(),words.end(),[](const Word &a,const Word &b){return a.projected<b.projected;});
        put(I,0);
        for(size_t lo=0;lo<words.size();){
            size_t hi=lo+1;while(hi<words.size()&&words[hi].projected==words[lo].projected)hi++;buckets++;
            for(size_t i=lo;i<hi;i++){auto x=unpack(words[i].original);int d1=words[i].original>>48;
                for(size_t j=i+1;j<hi;j++){int d=d1+int(words[j].original>>48);if(d>cap)continue;pairs++;
                    auto y=unpack(words[j].original);
                    Matrix w{mod(x[0]*y[3]-x[1]*y[2],n),mod(x[1]*y[0]-x[0]*y[1],n),
                             mod(x[2]*y[3]-x[3]*y[2],n),mod(x[3]*y[0]-x[2]*y[1],n)};
                    if(w[0]%m!=1||w[1]%m||w[2]%m||w[3]%m!=1)throw std::runtime_error("kernel normalization");
                    put(w,d);put({w[3],mod(-w[1],n),mod(-w[2],n),w[0]},d);
                }
            }lo=hi;
        }
    }
    void report(bool full) const {
        std::vector<int> hist(cap+2);std::vector<std::array<int,5>> data,missing;
        int count=0;for(int a=1;a<n;a+=m)for(int b=0;b<n;b+=m)for(int c=0;c<n;c+=m)for(int d=1;d<n;d+=m){
            if(mod(a*d-b*c,n)!=1)continue;count++;auto it=distances.find(pack({a,b,c,d}));
            int v=it==distances.end()?cap+1:it->second;hist[v]++;if(v>cap)missing.push_back({a,b,c,d,v});
            if(full)data.push_back({a,b,c,d,v});
        }
        if(Key(count)*order(m)!=order(n)||distances.size()+missing.size()!=size_t(count))throw std::runtime_error("kernel cardinality");
        std::cout<<"{\"n\":"<<n<<",\"quotientLevel\":"<<m<<",\"cap\":"<<cap<<",\"halfRadius\":"<<K<<",\"halfwords\":"<<words.size()<<",\"projectedBuckets\":"<<buckets<<",\"orderedInversePairs\":"<<2*pairs<<",\"kernelSize\":"<<count<<",\"histogram\":[";
        for(size_t i=0;i<hist.size();i++){if(i)std::cout<<',';std::cout<<hist[i];}std::cout<<']';
        auto out=[&](const char *key,const std::vector<std::array<int,5>> &v){std::cout<<",\""<<key<<"\":[";for(size_t i=0;i<v.size();i++){if(i)std::cout<<',';std::cout<<'[';for(int j=0;j<5;j++){if(j)std::cout<<',';std::cout<<v[i][j];}std::cout<<']';}std::cout<<']';};
        out("beyond",missing);if(full)out("points",data);std::cout<<"}\n";
    }
};
int main(int argc,char**argv){if(argc!=5)return 64;Kernel k(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));k.report(std::atoi(argv[4])!=0);}
