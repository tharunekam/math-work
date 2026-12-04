// Exact distribution of the minimum signed cost at rational price a/d.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <sstream>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

struct Count {
    std::array<std::uint64_t,8> limb{};
    Count(std::uint64_t n=0){limb[0]=n;}
    bool operator==(const Count& other) const{return limb==other.limb;}
    bool operator!=(const Count& other) const{return !(*this==other);}
    Count& operator+=(const Count& other){
        unsigned __int128 carry=0;
        for(unsigned i=0;i<limb.size();++i){
            carry+=static_cast<unsigned __int128>(limb[i])+other.limb[i];
            limb[i]=static_cast<std::uint64_t>(carry);carry>>=64;
        }
        if(carry)throw std::overflow_error("512-bit count overflow");
        return *this;
    }
    static Count power(int bit){Count x;x.limb[bit/64]=std::uint64_t(1)<<(bit%64);return x;}
    std::string hexadecimal() const {
        int i=7;while(i>0&&limb[i]==0)--i;
        std::ostringstream s;s<<std::hex<<limb[i];
        while(--i>=0)s<<std::setw(16)<<std::setfill('0')<<limb[i];
        return s.str();
    }
};

int main(int argc,char** argv){
    if(argc!=6){std::cerr<<"usage: scalar_price_distribution a d max_cost requested_widths_file output_tsv\n";return 2;}
    const int a=std::stoi(argv[1]),d=std::stoi(argv[2]),negative=d-a,cap=std::stoi(argv[3]);
    if(a<0||a>d||d>96||cap<1||cap>65535||std::gcd(a,d)!=1)return 2;
    std::ifstream req(argv[4]);std::set<int> widths;int w=0;
    while(req>>w)widths.insert(w);
    if(widths.empty()||*widths.begin()<1||*widths.rbegin()>510)return 2;
    std::ofstream out(argv[5]);
    if(!out)return 2;
    // Delta=F(n+1)-F(n) lies between -(d-a) and a.
    const int stride=cap+1;
    std::vector<Count> mass((d+1)*stride),next(mass.size()),hist(stride);
    mass[d*stride]=1; // n=0, base F(0)=0, Delta=F(1)=a.
    std::vector<int> lo(d+1,cap+1),hi(d+1,-1),nlo(d+1),nhi(d+1);
    lo[d]=hi[d]=0;
    for(int length=1;length<=*widths.rbegin();++length){
        std::fill(nlo.begin(),nlo.end(),cap+1);std::fill(nhi.begin(),nhi.end(),-1);
        for(int i=0;i<=d;++i){
            if(hi[i]<lo[i])continue;
            const int delta=i-negative;
            const int k=std::min(a,i);
            const int even=k+negative,odd=delta-k+negative;
            nlo[even]=std::min(nlo[even],lo[i]);nhi[even]=std::max(nhi[even],hi[i]);
            nlo[odd]=std::min(nlo[odd],std::min(cap,lo[i]+k));
            nhi[odd]=std::max(nhi[odd],std::min(cap,hi[i]+k));
            for(int f=lo[i];f<=hi[i];++f){
                auto& v=mass[i*stride+f];
                if(v==0)continue;
                next[even*stride+f]+=v;
                next[odd*stride+std::min(cap,f+k)]+=v;
                v=0;
            }
        }
        mass.swap(next);lo.swap(nlo);hi.swap(nhi);
        if(!widths.count(length))continue;
        std::fill(hist.begin(),hist.end(),Count(0));
        for(int i=0;i<=d;++i)for(int f=lo[i];f<=hi[i];++f)hist[f]+=mass[i*stride+f];
        Count total=0;for(const auto& n:hist)total+=n;
        if(total!=Count::power(length))throw std::logic_error("scalar word mass mismatch");
        for(int f=0;f<=cap;++f)if(hist[f]!=0)out<<length<<'\t'<<f<<'\t'<<hist[f].hexadecimal()<<'\n';
    }
    out.close();if(!out)return 2;
}
