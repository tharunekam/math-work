// Find square roots whose pairwise square averages are squares.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
using Edge = pair<int,int>;

bool compatible(int a, int b) {
    I z2=(I(a)*a+I(b)*b)/2;
    I z=static_cast<I>(sqrt(static_cast<long double>(z2)));
    return 2*z*z==I(a)*a+I(b)*b;
}
struct Search {
    int limit;
    vector<int> starts, destinations;
    array<I,6> counts{};
    array<vector<int>,6> first;
    explicit Search(int h) : limit(h), starts(h+2,0) {
        vector<Edge> edges;
        for(I u=2; u*u<=I(2)*h; ++u) {
            for(I v=1; v<u; ++v) {
                if((u-v)%2==0 || gcd(u,v)!=1)continue;
                I m=u*u-v*v, n=2*u*v, a=abs(m-n), b=m+n;
                if(b>h)continue;
                for(I k=1;k*b<=h;k+=2)edges.emplace_back(k*a,k*b);
            }
        }
        sort(edges.begin(),edges.end());
        if(adjacent_find(edges.begin(),edges.end())!=edges.end())throw logic_error("duplicate edge");
        for(auto [a,b]:edges) {
            if(!compatible(a,b))throw logic_error("non-square edge");
            ++starts[a+1];
            destinations.push_back(b);
        }
        partial_sum(starts.begin(),starts.end(),starts.begin());
        if(h<=1500)for(int a=1;a<=h;a+=2)for(int b=a+2;b<=h;b+=2)
            if(compatible(a,b)!=binary_search(destinations.begin()+starts[a],destinations.begin()+starts[a+1],b))
                throw logic_error("independent pair oracle");
    }
    void extend(vector<int>& clique,const vector<int>& common,int divisor) {
        for(size_t j=0;j<common.size();++j) {
            int b=common[j], d=gcd(divisor,b);
            clique.push_back(b);
            size_t len=clique.size();
            if(d==1) {
                ++counts[len];
                if(first[len].empty())first[len]=clique;
            }
            if(len<5 && j+1<common.size()) {
                vector<int> next;
                set_intersection(common.begin()+j+1,common.end(),
                    destinations.begin()+starts[b],destinations.begin()+starts[b+1],back_inserter(next));
                if(!next.empty())extend(clique,next,d);
            }
            clique.pop_back();
        }
    }
    void report() {
        for(int a=1;a<=limit;a+=2) {
            vector<int> clique{a}, common(destinations.begin()+starts[a],destinations.begin()+starts[a+1]);
            extend(clique,common,a);
        }
        cout<<"{\"H\":"<<limit<<",\"all_odd_edges\":"<<destinations.size()<<",\"primitive\":[";
        for(int k=2;k<=5;++k) {
            if(k!=2)cout<<",";
            cout<<"{\"size\":"<<k<<",\"count\":"<<counts[k]<<",\"first\":[";
            for(size_t i=0;i<first[k].size();++i){if(i)cout<<",";cout<<first[k][i];}
            cout<<"]}";
        }
        cout<<"]}\n";
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    int h=stoi(argv[1]);
    if(h<1||h>100000000)return 2;
    Search(h).report();
}
