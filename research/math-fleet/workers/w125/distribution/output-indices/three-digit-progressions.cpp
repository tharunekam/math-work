#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

bool possible(int y) {
    int mask=1023;
    for (int power:{100,10,1}) {
        int d=(y/power)%10;
        mask=((mask<<d)|(mask>>d))&1023;
    }
    return mask!=0;
}
int main() {
    constexpr int q=1000, period=2*q;
    std::array<bool,q> legal;
    for (int y=0;y<q;y++) legal[y]=possible(y);
    int best=0,ways=0,example_c=0,example_d=0,example_a=0,min_bad=period;
    std::vector<int> hist(period);
    for(int c=0;c<q;c++){
        std::vector<int> bad;
        for(int j=0;j<period;j++) if(!legal[(j*(j+1)/2+c)%q]) bad.push_back(j);
        min_bad=std::min(min_bad,int(bad.size()));
        for(int d=1;d<period;d++)if(std::gcd(d,period)==1) {
            // Sorted inverse images under multiplication by d. Here d is the inverse stride.
            std::vector<int> pos;
            for(int j:bad)pos.push_back(j*d%period);
            std::sort(pos.begin(),pos.end());
            int longest=0;
            for(std::size_t i=0;i<pos.size();i++){
                int gap=(pos[(i+1)%pos.size()]-pos[i]+period)%period-1;
                longest=std::max(longest,gap);
                if(gap==best)ways++;
                if(gap>best){
                    best=gap;ways=1;example_c=c;
                    for(int u=1;u<period;u++)if(d*u%period==1){example_d=u;break;}
                    example_a=example_d*(pos[i]+1)%period;
                }
            }
            hist[longest]++;
        }
    }
    std::cout<<"bad_words="<<std::count(legal.begin(),legal.end(),false)<<" min_bad_indices="<<min_bad
             <<" maximal_run="<<best<<" maximal_gaps="<<ways<<" first_control="<<example_a<<","<<example_d<<","<<example_c<<"\n";
    for(int j=best;j>=best-25;j--)if(hist[j])std::cout<<j<<" "<<hist[j]<<"\n";
}
