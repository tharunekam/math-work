// Finite anchor constructions for the positive gap remaining between the known
// near and far bands. Each bit refers to c=m+3*i. All arithmetic is integral.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Shape { int base, special, incident, inside; };
int offset(Shape s,int t) {
    const int internal=s.inside==0?0:s.inside==1?(t>=2):t*(t-1)/2;
    return s.base+s.incident*t+internal;
}
int near_ratio(int m) {
    if (m>=4499059) return 400;
    if (m>=1049418) return 200;
    if (m>=64880) return 100;
    if (m>=27591) return 60;
    if (m>=14303) return 40;
    return 25;
}
void solve(int m,int max_special) {
    const int top=512*m, low=(near_ratio(m)-1)*m/3+1, high=511*m/3;
    const int max_offset=5+3*max_special+max_special*(max_special-1)/2;
    int max_a=1;
    while ((max_a+1)<=top/(max_a+1)) ++max_a;
    std::vector<std::vector<int>> max_b(max_offset+1,std::vector<int>(max_a+1));
    for (int h=1;h<=max_offset;++h) {
        const int length=m-h;
        int divisor=1;
        for (int a=1;a<=max_a;++a) {
            if (length%a==0) divisor=a;
            max_b[h][a]=(length-1)/divisor;
        }
    }
    std::vector<std::vector<int>> envelope(max_offset+1,std::vector<int>(max_a+1));
    for(int k=0;k<=max_special;++k) for(int base=1;base<=5;++base)
      for(int incident=0;incident<=3;++incident) for(int inside=0;inside<=2;++inside) {
        if ((k==0 && incident!=0) || (k<2 && inside!=0)) continue;
        const Shape s{base,k,incident,inside};
        const int h=offset(s,k);
        if(h>=m-1) continue;
        for(int a=2;a<=max_a;++a) {
            int b=std::min(m-h-1,(top-h)/a);
            if(b<=envelope[h][a]) continue;
            for(int t=0;t<=k && b>envelope[h][a];++t)
                b=std::min(b,max_b[offset(s,t)][a]);
            envelope[h][a]=std::max(envelope[h][a],b);
        }
    }
    std::vector<bool> covered(high+1);
    for(int h=1;h<=max_offset;++h) for(int a=2;a<=max_a;++a) {
        const int start=std::max(a,(m+3*low-h+a-1)/a);
        const int stop=envelope[h][a];
        for(int b=start;b<=stop;++b) {
            const int g=h+a*b-m;
            if(g%3==0 && g/3<=high) covered[g/3]=true;
        }
    }
    int missing=0,first=0;
    for(int i=low;i<=high;++i) if(!covered[i]) {
        if(!missing)first=3*i;
        ++missing;
    }
    std::cout<<m<<','<<low<<','<<high<<','<<(high-low+1-missing)<<','<<missing<<','<<first<<'\n';
}
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    const int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]),k=std::atoi(argv[3]);
    if(lo<1500 || hi<lo || hi>20000 || k<0 || k>24)return 2;
    std::cout<<"m,first_gap_index,last_gap_index,covered,missing,first_missing_gap\n";
    for(int m=lo;m<=hi;++m)solve(m,k);
}
