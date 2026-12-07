#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word=std::uint64_t;
constexpr int P=1000003, CAP=119, JOIN=43;
using Seq=std::array<int,CAP+1>;
using Sig=std::array<int,11>;
struct Hash{size_t operator()(const Sig& s)const{
    size_t h=119;for(unsigned x:s)h=(h^x)*0x9e3779b185ebca87ULL;return h;
}};
#include "residual-inverse.hpp"
struct Sieve {
    ResidualSigns residual;Word checks=0,passed=0;
    int H, order, best=0;std::string family;Seq a{},b{},ia{},ib{},parity{},rough{};
    std::array<std::unordered_set<Word>,CAP/2+2> allowed;
    std::array<std::unordered_set<Sig,Hash>,JOIN+1> prefix;
    std::unordered_map<Sig,std::vector<Word>,Hash> join;
    Word masks=0,early=0,matched=0,late=0;
    int reduce(long long x){int u=x%P;return u<0?u+P:u;}
    void next_inverse(int n,const Seq& s,Seq& inv){
        int sum=0;for(int j=1;j<=n;j++)sum-=s[j]*inv[n-j];inv[n]=reduce(sum);
    }
    int ghost(int n,const Seq& s,const Seq& inv){
        long long sum=0;for(int j=1;j<=n;j++)sum+=static_cast<long long>(j*s[j])*inv[n-j];
        return reduce(sum);
    }
    Sieve(std::string f,int d,int N):H(N),order(d),family(f){
        a[0]=b[0]=ia[0]=ib[0]=parity[0]=1;
        Word D=1;for(int i=1;i<=9;i++)D^=D<<i;
        for(int n=1;n<=H;n++){
            for(int j=1;j<=45&&j<=n;j++)if((D>>j)&1U)parity[n]^=parity[n-j];
            rough[n]=std::gcd(n,210)==1;
        }
        int len=(H+1)/2;
        std::set<Word> words;
        if(f=="period"){
            for(int p=1;p<=d;p++)for(Word w=0;w<(Word(1)<<p);w+=2){
                Word bits=0;for(int j=0;j<len;j++)bits|=((w>>(j%p))&1U)<<j;words.insert(bits);
            }
        }else if(f=="walsh"){
            int base=0;while((1<<base)<len)base++;
            for(Word seed=0;seed<(Word(1)<<base);seed++){
                std::array<int,64> val{};
                for(int j=1;j<len;j++){
                    int lowest=j&-j;
                    val[j]=val[j-lowest]^int((seed>>__builtin_ctz(lowest))&1);
                }
                Word word=0;for(int j=0;j<len;j++)word|=Word(val[j])<<j;
                words.insert(word);
            }
        }else if(f=="difference"){
            // Enumerate the first 2d differences. Keep a seed only if some
            // binary relation continues it, then extend with that relation.
            for(Word seed=0;seed<(Word(1)<<(2*d));seed++){
                for(Word rel=0;rel<(Word(1)<<d);rel++){
                    bool good=true;Word v=seed;
                    for(int j=d;j<len-1;j++){
                        int next=0;for(int i=1;i<=d;i++)next^=((rel>>(i-1))&(v>>(j-i))&1U);
                        if(j<2*d&&next!=int((v>>j)&1U)){good=false;break;}
                        v|=Word(next)<<j;
                    }
                    if(!good)continue;
                    Word z=0;for(int j=1;j<len;j++)z|=(((v>>(j-1))^(z>>(j-1)))&1U)<<j;
                    words.insert(z);
                }
            }
        }else if(f!="anf")std::abort();
        // If the masks are identically zero, F=(1+x)A(x^2) and its
        // signed ghost equals 1 at each positive odd degree.
        for(Word v:words)if(v){masks++;for(int j=1;j<=len;j++)allowed[j].insert(v&((Word(1)<<j)-1));}
    }
    void targets(int n,Sig sig,int i,Word code){
        for(int v=-parity[n];v<=parity[n];v+=2){
            if(n==1&&v!=1)continue;
            b[n]=v;next_inverse(n,b,ib);int j=i;if(rough[n])sig[j++]=ghost(n,b,ib);
            if(n>=17&&rough[n])prefix[n].insert(sig);
            Word w=code|(Word(v<0)<<(n-1));
            if(n==JOIN)join[sig].push_back(w);else targets(n+1,sig,j,w);
        }
    }
    bool admit(int n,int s,Word prev,Word& mask){
        mask=prev;
        if(family=="anf"){
            if(n==1)return s==1;
            if(__builtin_popcount(static_cast<unsigned>(n))<=order)return true;
            int face=0,rest=n;
            for(int i=0;i<=order;i++){int coordinate=rest&-rest;face|=coordinate;rest^=coordinate;}
            int prod=a[rest];
            for(int j=(face-1)&face;j;j=(j-1)&face)prod*=a[rest|j];
            return s==prod;
        }
        if(n%2==0)return true;
        if(n==1&&s!=1)return false;
        int j=n/2;mask|=Word(s!=a[n-1])<<j;
        return allowed[j+1].count(mask);
    }
    bool physicalProjection(int h){
        ++checks;Seq diff{};
        for(int w:{2,3,5,7}){
            for(int j=1;j<=h/w;j++)if(std::gcd(j,210)==1){
                int n=w*j;diff[n]=reduce(ghost(n,b,ib)-ghost(n,a,ia));
            }
            if(!residual.compatible(w,h,diff))return false;
        }
        ++passed;return true;
    }
    void extend(int n,Word mask){
        late++;
        for(int x:{1,-1}){
            Word z;if(!admit(n,x,mask,z))continue;a[n]=x;next_inverse(n,a,ia);
            int desired=rough[n]?ghost(n,a,ia):0;
            for(int v=-parity[n];v<=parity[n];v+=2){
                b[n]=v;next_inverse(n,b,ib);
                if(rough[n]&&desired!=ghost(n,b,ib))continue;
                if((n==47||n==53||n==59||n==67||n==79||n==97||n==H)&&!physicalProjection(n))continue;
                best=std::max(best,n);if(n<H)extend(n+1,z);
                if(best==H)return;
            }
        }
    }
    void assign(int n,int i,Sig sig,Word last){
        early++;
        for(int u:{1,-1}){
            Word mask;if(!admit(n,u,last,mask))continue;
            a[n]=u;next_inverse(n,a,ia);
            int j=i;if(rough[n])sig[j++]=ghost(n,a,ia);
            if(n>=17&&rough[n]&&!prefix[n].count(sig))continue;
            if(n<JOIN){assign(n+1,j,sig,mask);if(best==H)return;continue;}
            for(Word w:join.at(sig)){
                matched++;
                for(int k=1;k<=JOIN;k++){b[k]=parity[k]*((w>>(k-1))&1U?-1:1);next_inverse(k,b,ib);}
                if(!physicalProjection(JOIN))continue;best=std::max(best,JOIN);if(JOIN<H)extend(JOIN+1,mask);if(best==H)return;
            }
        }
    }
    void run(){targets(1,{},0,0);Sig flat;flat.fill(1);
        if(join.count(flat))std::abort();
        assign(1,0,{},0);
        std::cout<<"checks "<<checks<<" passed "<<passed<<" family "<<family<<" d "<<order<<" horizon "<<H<<" nonzero_masks "<<masks<<" early "<<early<<" join "<<matched<<" late "<<late<<" last "<<best<<"\n";}
};
int main(int argc,char**argv){
    if(argc!=4)return 2;int d=std::stoi(argv[2]),h=std::stoi(argv[3]);
    if(d<1||d>12||h<JOIN||h>CAP)return 2;Sieve s(argv[1],d,h);s.run();
}
