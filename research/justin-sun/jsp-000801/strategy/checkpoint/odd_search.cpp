#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Mask = uint64_t;
constexpr int width = 1024;
constexpr int origin = 512;
struct SignedSums {
    bitset<width> even, odd;
    SignedSums extend(int j) const {
        // Odd value 2j+1. Indices k are coordinates 2k and 2k+1.
        SignedSums t;
        t.even=even | (odd<<(j+1)) | (odd>>j);
        t.odd=odd | (even<<j) | (even>>(j+1));
        return t;
    }
    Mask odd_mask() const {
        Mask m=0;
        for(int i=0;i<64;i++) if(odd[origin+i]) m|=Mask{1}<<i;
        return m;
    }
};
int n,goal,C[65][6];
vector<Mask> allow;
vector<int> ranks[5],picked;
uint64_t nodes;
bool found;
const Mask full=~Mask{0};
void setup(int k,int lo,int rank,const SignedSums &s){
    if(k==4){
        for(int j=lo;j<n;++j){
            if(!s.odd[origin+j]) allow[rank+C[j][5]]=s.extend(j).odd_mask();
        }
        return;
    }
    for(int j=lo;j<n;++j){
        if(n-j<5-k) break;
        if(!s.odd[origin+j]) setup(k+1,j+1,rank+C[j][k+1],s.extend(j));
    }
}
void dfs(Mask available){
    ++nodes;
    int rem=goal-picked.size();
    if(rem<=0){
        for(int j:picked) cout<<2*j+1<<" ";
        cout<<"\n";found=true;return;
    }
    while(popcount(available)>=rem){
        int j=countr_zero(available);
        available&=available-1;
        Mask next=available;
        int off=C[j][5];
        for(int rk:ranks[4]) {
            next &= allow[off+rk];
            if(popcount(next)+1<rem)break;
        }
        if(popcount(next)+1<rem)continue;
        array<size_t,5> len{};
        for(int k=4;k>=1;k--){
            len[k]=ranks[k].size();
            for(int a:ranks[k-1])ranks[k].push_back(a+C[j][k]);
        }
        picked.push_back(j);
        dfs(next);
        picked.pop_back();
        if(found)return;
        for(int k=1;k<=4;k++)ranks[k].resize(len[k]);
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    n=atoi(argv[1]);goal=atoi(argv[2]);if(n>64||n<5||goal<0||goal>n)return 1;
    for(int i=0;i<=n;i++){C[i][0]=1;for(int j=1;j<=5;++j)C[i][j]=i?C[i-1][j]+C[i-1][j-1]:0;}
    allow.assign(C[n][5],full);
    SignedSums s;s.even[origin]=1;setup(0,0,0,s);
    ranks[0].push_back(0);
    auto start=chrono::steady_clock::now();
    dfs(n==64?full:(Mask{1}<<n)-1);
    cout<<"N="<<n<<" max="<<2*n-1<<" goal="<<goal<<" found="<<found<<" nodes="<<nodes<<" search_sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
