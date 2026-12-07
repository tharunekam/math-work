#include <array>
#include <bit>
#include <iostream>
#include <vector>
using Mask=unsigned __int128;
using Layer=std::array<std::array<Mask,13>,81>;
struct Choice {int b,h,g;};
Layer next(const Layer& from,const std::vector<Choice>& opt) {
    Layer to{};
    for(int b=0;b<=80;b++)for(int g=0;g<=12;g++) {
        const Mask old=from[b][g];if(!old)continue;
        for(auto t:opt)if(b+t.b<=80 && g+t.g<=12)to[b+t.b][g+t.g]|=old<<t.h;
    }
    return to;
}
int main() {
    int H,idx;
    while(std::cin>>H>>idx){
        Layer dp{};dp[0][0]=1;
        for(int i=0;i<18;i++){
            int n;std::cin>>n;std::vector<Choice> options(n);
            for(auto &t:options)std::cin>>t.b>>t.h>>t.g;
            dp=next(dp,options);
        }
        std::cout<<H<<' '<<idx<<' '<<int(dp[80][12]>>(3*H)&1)<<'\n';
    }
    return std::cin.eof()?0:1;
}
