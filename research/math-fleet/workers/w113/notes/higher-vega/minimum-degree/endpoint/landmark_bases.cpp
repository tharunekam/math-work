#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using std::int64_t;
using std::vector;

int main() {
    int n=0;
    std::cin >> n;
    assert(12 <= n && n <= 25);
    vector<int> labels(n);
    for (int &p: labels) std::cin >> p;
    int basis_count=0, independent=0;
    std::set<vector<int64_t>> vertices;
    const unsigned limit=1U<<n;
    for (unsigned mask=(1U<<12)-1;mask<limit;) {
        vector<int> active;
        for(int j=0;j<n;++j) if(mask>>j&1U) active.push_back(j);
        assert(active.size()==12);
        ++basis_count;
        int64_t a[12][13]={};
        for(int i=0;i<12;++i) {
            for(int j=0;j<12;++j) a[i][j]=(labels[active[j]]>>i)&1;
            a[i][12]=1;
        }
        bool full=true;
        int64_t previous=1;
        for(int j=0;j<12;++j) {
            int p=j;
            while(p<12 && a[p][j]==0) ++p;
            if(p==12) {full=false;break;}
            if(p!=j) for(int k=j;k<13;++k) std::swap(a[p][k],a[j][k]);
            int64_t pivot=a[j][j];
            for(int i=j+1;i<12;++i) {
                for(int k=j+1;k<13;++k) {
                    int64_t d=a[i][k]*pivot-a[i][j]*a[j][k];
                    assert(d%previous==0);
                    a[i][k]=d/previous;
                    assert(std::abs(a[i][k])<10000000);
                }
                a[i][j]=0;
            }
            previous=pivot;
        }
        if(full) {
            ++independent;
            int64_t determinant=a[11][11];vector<int64_t> nums(12);
            for(int j=11;j>=0;--j) {
                int64_t t=a[j][12]*determinant;
                for(int k=j+1;k<12;++k) t-=a[j][k]*nums[k];
                assert(t%a[j][j]==0);
                nums[j]=t/a[j][j];
            }
            vector<int64_t> out(n+1,0);
            out[0]=3*std::abs(determinant);
            bool ok=true;
            for(int j=0;j<12;++j) {
                auto value=determinant>0?nums[j]:-nums[j];
                if(value<0) ok=false;
                out[1+active[j]]=value;
            }
            if(ok) {
                int64_t g=out[0];
                for(auto v:out) g=std::gcd(g,v);
                for(auto &v:out) v/=g;
                assert(std::accumulate(out.begin()+1,out.end(),int64_t(0))==out[0]);
                vertices.insert(out);
            }
        }
        unsigned low=mask&-mask,next=mask+low;
        mask=next|(((next^mask)/low)>>2);
    }
    std::cerr<<"bases "<<basis_count<<" nonsingular "<<independent<<" vertices "<<vertices.size()<<"\n";
    for(const auto &v:vertices) {
        for(auto x:v) std::cout<<x<<' ';
        std::cout<<'\n';
    }
}
