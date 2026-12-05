// Independent local-index descent test on actual eleven-row boards.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int r=11;
using Matrix=std::array<std::array<int,r>,r>;
int absolute_det(Matrix a,int n) {
    if (!n) return 1;
    int prev=1;
    for (int j=0;j<n-1;++j) {
        int p=j;
        while(p<n && !a[p][j]) ++p;
        if(p==n) return 0;
        std::swap(a[j],a[p]);
        int pivot=a[j][j];
        for(int i=j+1;i<n;++i) for(int k=j+1;k<n;++k) {
            auto v=std::int64_t(a[i][k])*pivot-std::int64_t(a[i][j])*a[j][k];
            if(v%prev) throw std::logic_error("inexact elimination");
            a[i][k]=v/prev;
        }
        prev=pivot;
    }
    return std::abs(a[n-1][n-1]);
}

void audit(std::array<unsigned,r> rows) {
    unsigned support=0;
    for(auto s:rows) support|=s;
    std::vector<std::array<int,r>> c;
    // One signed unit for each row suffices over every enlarged ground.
    for(int i=0;i<r;i++){std::array<int,r> v{};v[i]=1;c.push_back(v);}
    for(unsigned t=1;t<=support;++t) if(!(t&~support)&&std::popcount(t)==5) {
        std::array<int,r> v{};int size=0;
        for(int i=0;i<r;i++) if((t&rows[i])==rows[i]) {
            unsigned omitted=t^rows[i];
            v[i]=std::popcount(t&(omitted-1))%2?-1:1;
            ++size;
        }
        if(size>=2)c.push_back(v);
    }
    const unsigned n=c.size(),total=1u<<n, unit_rows=(1u<<r)-1;
    if(n>25)throw std::runtime_error("too many nontrivial columns");
    std::vector<unsigned char> minors(total,0);
    std::vector<unsigned> nonunit;
    std::map<int,std::uint64_t> hist;
    for(unsigned mask=0;mask<total;mask++){
        if(std::popcount(mask)!=r)continue;
        const unsigned rows_left=unit_rows & ~mask;
        Matrix a{};int i=0;
        for(unsigned s=rows_left;s;s&=s-1){
            int j=0;
            for(unsigned b=mask&~unit_rows;b;b&=b-1)
                a[i][j++]=c[std::countr_zero(b)][std::countr_zero(s)];
            ++i;
        }
        int d=absolute_det(a,i);
        if(d>255)throw std::runtime_error("wider determinant storage needed");
        minors[mask]=d;
        ++hist[d];
        if(d>1)nonunit.push_back(mask);
    }
    std::uint64_t pairs=0,unchanged=0,lower=0,gaps=0,unit=0;
    for(auto m:nonunit){
        int d=minors[m];
        for(unsigned extra=(total-1)^m;extra;extra&=extra-1){
            unsigned b=extra&-extra;
            int index=d,least=d;
            for(unsigned remove=m;remove;remove&=remove-1){
                int x=minors[(m^(remove&-remove))|b];
                index=std::gcd(index,x);
                if(x)least=std::min(least,x);
            }
            ++pairs;
            if(index==d)++unchanged;
            else if(least<d){++lower;if(least==1)++unit;}
            else {++gaps;std::cout<<"gap "<<m<<" "<<b<<" "<<d<<" "<<index<<"\n";}
        }
    }
    std::cout<<"rows";for(auto s:rows)std::cout<<" "<<s;
    std::cout<<"\nbases";for(auto [d,n]:hist)std::cout<<" "<<d<<"="<<n;
    std::cout<<"\nreplacement_tests "<<pairs<<" same_lattice "<<unchanged<<" smaller "<<lower
             <<" directly_unit "<<unit<<" failed_descent "<<gaps<<"\n"<<std::flush;
}

int main(){
    std::array<unsigned,r> rows{};
    while(std::cin>>rows[0]){
        for(int i=1;i<r;++i)if(!(std::cin>>rows[i]))return 2;
        audit(rows);
    }
    return std::cin.eof()?0:2;
}
