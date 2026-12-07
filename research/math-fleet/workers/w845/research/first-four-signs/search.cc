#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
constexpr int H=14;
struct Search{
    int word,limit,latest=0;std::uint64_t visited=0,levels[H+1]={};
    int a[9][H+1]={};
    std::string witness;
    bool stop;
    Search(int w,int h,bool st):word(w),limit(h),stop(st){for(auto& r:a)r[0]=1;}
    void dfs(int n){
        visited++;int p[H+1]={1};
        for(int w=1;w<=9;w++)for(int d=n;d>=w;d--)for(int j=w;j< n&&j<=d;j+=w)p[d]+=a[w-1][j/w]*p[d-j];
        int ws[9],s=0;for(int w=1;w<=9;w++)if(n%w==0)ws[s++]=w;
        for(int mask=0;mask<(1<<s);mask++){
            if(n<=4&&((mask&1)!=((word>>(n-1))&1)))continue;
            int value=p[n]+s-2*__builtin_popcount(mask);if(std::abs(value)>1)continue;
            for(int i=0;i<s;i++)a[ws[i]-1][n/ws[i]]=(mask>>i&1)?-1:1;
            levels[n]++;
            if(n>latest){latest=n;witness.clear();for(int w=1;w<=9;w++){
                if(w>1)witness+="/";for(int d=w;d<=n;d+=w)witness+=(a[w-1][d/w]>0?'+':'-');}}
            if(n<limit)dfs(n+1);if(stop&&latest==limit)return;
        }
    }
};
int main(){
    for(int mask=0;mask<16;mask++){
        Search s(mask,H,true);s.dfs(1);
        std::cout<<mask<<" "<<s.latest<<" "<<s.visited<<" "<<s.witness<<"\n";
    }
}
