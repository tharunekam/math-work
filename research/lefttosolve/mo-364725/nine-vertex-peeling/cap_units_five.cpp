// Verify signed top minors for every cap deletion still outside the rank-nine bound.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using U = std::uint64_t;
constexpr int max_h=14;
constexpr int prime=1000003;
using Row=std::array<int,max_h>;
using Counts=std::array<U,6>; // families, eligible, binary-deficient, other-prime-deficient, unit, fallback-unit

int power(int x,int n,int p) {
    int v=1;
    for (;n;n/=2,x=int(1LL*x*x%p)) if(n%2)v=int(1LL*v*x%p);
    return v;
}

int det_residue(const std::vector<Row>& rows,U chosen,int h) {
    Row a[max_h]; int size=0;
    for(U m=chosen;m;m&=m-1)a[size++]=rows[std::countr_zero(m)];
    if(size!=h)std::abort();
    int det=1;
    for(int j=0;j<h;++j) {
        int k=j; while(k<h && a[k][j]==0)++k;
        if(k==h)return 0;
        if(k!=j){std::swap(a[k],a[j]);det=-det;}
        int pivot=a[j][j],inv=power((prime+pivot)%prime,prime-2,prime);
        det=int(1LL*det*pivot%prime);
        for(int i=j+1;i<h;++i)if(a[i][j]){
            int factor=int(1LL*inv*a[i][j]%prime);
            for(int l=j+1;l<h;++l)a[i][l]=int((a[i][l]-1LL*factor*a[j][l])%prime);
        }
    }
    return (prime+det)%prime;
}

struct Audit {
    int h,limit; std::vector<int> tops,masks,order; std::vector<Row> rows;
    std::vector<U> known; Counts &counts; std::mt19937 generator{109};
    U binary_basis(U available) const {
        std::array<int,max_h> pivots{}; U basis=0;
        for(int r:order)if(available>>r&1){
            int x=masks[r];
            while(x){int j=std::countr_zero(static_cast<unsigned>(x));
                if(!pivots[j]){pivots[j]=x;basis|=U(1)<<r;break;}x^=pivots[j];
            }
        }
        return basis;
    }
    bool deficient(U available,int p) const {
        Row a[64]{};int m=0;
        for(U mask=available;mask;mask&=mask-1)a[m++]=rows[std::countr_zero(mask)];
        for(int j=0;j<h;++j){
            int pivot=j;while(pivot<m && a[pivot][j]==0)++pivot;
            if(pivot==m)return true;
            std::swap(a[j],a[pivot]);int inv=power((p+a[j][j])%p,p-2,p);
            for(int i=j+1;i<m;++i)if(a[i][j]){
                int q=a[i][j]*inv%p;
                for(int k=j+1;k<h;++k)a[i][k]=(a[i][k]-q*a[j][k])%p;
            }
        }
        return false;
    }
    void certify(U available) {
        for(U subset:known)if((subset & available)==subset){++counts[4];return;}
        for(int trial=0;trial<96;++trial){
            U basis=binary_basis(available);
            if(std::popcount(basis)<h){++counts[2];return;}
            int d=det_residue(rows,basis,h);
            // Every original column has at most five entries of absolute value one.
            // Hadamard bounds |det| by 5^(h/2) <= 78125 for h <= 14.
            if(d==1||d==prime-1){++counts[4];if(trial)++counts[5];if(known.size()<512)known.push_back(basis);return;}
            if(!trial)for(int p:{3,5,7,11,13})if(deficient(available,p)){++counts[3];return;}
            std::shuffle(order.begin(),order.end(),generator);
        }
        std::cerr<<"unresolved rows="<<available<<" tops";for(int t:tops)std::cerr<<" "<<t;
        std::cerr<<"\n";std::exit(3);
    }
    void subsets(U available,int start,int left){
        certify(available);
        if(left)for(int i=start;i<int(rows.size());++i)subsets(available^(U(1)<<i),i+1,left-1);
    }
    void run(){
        ++counts[0];int singles=0;
        for(int r=0;r<256;++r)if(std::popcount(static_cast<unsigned>(r))==4){
            int mask=0;Row v{};
            for(int j=0;j<h;++j)if((r&tops[j])==r){
                int missing=tops[j]^r;v[j]=(std::popcount(static_cast<unsigned>(tops[j]&(missing-1)))%2)?-1:1;
                mask|=1<<j;
            }
            int degree=std::popcount(static_cast<unsigned>(mask));if(degree==1)++singles;
            if(degree>=2){order.push_back(rows.size());rows.push_back(v);masks.push_back(mask);}
        }
        int max_drop=std::min(limit-singles,int(rows.size())-h-10);
        if(max_drop<0)return;
        ++counts[1];subsets((U(1)<<rows.size())-1,0,max_drop);
    }
};

int main(int argc,char**argv){
    if(argc!=2)return 2;
    int h=std::atoi(argv[1]);if(h<10||h>max_h)return 2;
    Counts counts{};std::vector<int> tops(h);
    while(std::cin>>tops[0]){
        for(int j=1;j<h;++j)if(!(std::cin>>tops[j]))return 2;
        for(int t:tops)if(t<=0||t>=256||std::popcount(static_cast<unsigned>(t))!=5)return 2;
        Audit a{h,3*h-20,tops,{},{},{},{},counts};a.run();
    }
    std::cout<<"families eligible deficient2 deficient_p unit fallback_unit\n";
    for(U n:counts)std::cout<<n<<" ";std::cout<<"\n";
}
