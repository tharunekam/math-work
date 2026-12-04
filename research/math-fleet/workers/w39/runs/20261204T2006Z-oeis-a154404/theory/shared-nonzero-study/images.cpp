// Finite Fibonacci-image inventory for the shared-prime sufficient condition.
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <set>
#include <vector>

int main() {
    std::ifstream input("old-small.txt");
    if(!input)return 1;
    std::set<int> old;
    for(int p;input>>p;)old.insert(p);
    const int maxp=100000;
    std::vector<bool> composite(maxp+1);
    std::ofstream sizes("image-sizes.tsv");
    int count=0, matched=0;
    long double full_cost=0, sparse_cost=0;
    for(int p=2;p<=maxp;++p) {
        if(!composite[p]) {
            for(int j=2*p;j<=maxp;j+=p)composite[j]=true;
            if(p>2&&!old.count(p)) {
                std::vector<unsigned char> seen(p);
                int a=0,b=1,period=0,images=0;
                do {
                    if(!seen[a]) {seen[a]=1;++images;}
                    int c=a+b;if(c>=p)c-=p;
                    a=b;b=c;++period;
                } while(a||b!=1);
                sizes<<p<<' '<<period<<' '<<images<<'\n';
                ++count;full_cost-=std::log1p(-1.L/images);
                if(p>=16*period) {++matched;sparse_cost-=std::log1p(-1.L/images);}
            }
        }
        if(p==100||p==1000||p==10000||p==30285||p==100000)
            std::cout<<std::setprecision(15)<<p<<' '<<count<<' '<<full_cost<<' '<<matched<<' '<<sparse_cost<<'\n';
    }
}
