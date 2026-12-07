#include <array>
// At a degree w*k with w in {2,3,5,7} and k coprime to 210,
// w is the only surviving weight dividing that degree after row 1 removal.
struct Isolated {
    static constexpr int P=65521;
    using Five=std::array<unsigned short,5>;
    struct Hash{size_t operator()(const Five& k)const{
        size_t h=1;for(unsigned x:k)h=(h^x)*0x9e3779b185ebca87ULL;return h;
    }};
    int rough19[5]{1,11,13,17,19};
    std::unordered_map<Five,std::vector<unsigned>,Hash> rows;
    std::array<std::unordered_set<Five,Hash>,5> shortKeys;
    int a[140]{},g[140]{},wanted[140]{},last=0,vis=0;
    int inv[8]{};
    int mod(long long z){int x=z%P;return x<0?x+P:x;}
    Isolated(){
        for(int d:{2,3,5,7})for(int k=1;k<=d;k++)if((1+k*P)%d==0){inv[d]=(1+k*P)/d;break;}
        build(1,0,0,{});
    }
    void build(int n,int j,unsigned word,Five key){
        int z=0;for(int i=1;i<n;i++)z-=a[i]*g[n-i];
        for(int x:{1,-1}){
            a[n]=x;g[n]=mod(z+n*x);int k=j;
            if(n==rough19[k]){key[k++]=g[n];if(k<5)shortKeys[k].insert(key);}
            unsigned w=word|(unsigned(x<0)<<(n-1));
            if(n==19)rows[key].push_back(w);else build(n+1,k,w,key);
        }
    }
    bool tail(int n){
        if(n>last)return true;if(++vis>30000)return true;
        int z=0;for(int k=1;k<n;k++)z-=a[k]*g[n-k];
        for(int v:{-1,1}){
            a[n]=v;g[n]=mod(z+n*v);
            if(wanted[n]!=-1&&wanted[n]!=g[n])continue;
            if(tail(n+1))return true;
        }return false;
    }
    bool one(int d,int h,const CA& first,const CA& output){
        int max=h/d,cnt=0;Five key{};last=0;
        for(int n=1;n<=max;n++){
            if(std::gcd(n,210)==1){
                wanted[n]=mod(static_cast<long long>(output[n*d]-first[n*d])*inv[d]);
                if(n<=19)key[cnt++]=wanted[n];last=n;
            }else wanted[n]=-1;
        }
        if(cnt==0)return true;if(cnt<5)return shortKeys[cnt].count(key);
        auto found=rows.find(key);if(found==rows.end())return false;
        if(last==19)return true;
        vis=0;for(unsigned code:found->second){
            for(int n=1;n<=19;n++){
                a[n]=1-2*int((code>>(n-1))&1);int u=n*a[n];
                for(int i=1;i<n;i++)u-=a[i]*g[n-i];g[n]=mod(u);
            }
            if(tail(20))return true;
        }
        return false;
    }
    bool valid(int h,const CA&first,const CA&output){
        for(int d:{2,3,5,7})if(!one(d,h,first,output))return false;
        return true;
    }
};
