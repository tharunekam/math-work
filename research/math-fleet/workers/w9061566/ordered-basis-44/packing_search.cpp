#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>

constexpr int N=328;

struct Search {
    std::mt19937_64 rng;
    int k, targetSum, cap, lowerCount;
    std::vector<int> points;
    std::array<int,2*N+2> present{};
    std::array<int,2*N+2> count{};
    std::array<int,2*N+2> changes{};
    std::array<int,2*N+2> stamp{};
    int epoch=0, score=0;
    int roll(int n) { return static_cast<int>(rng()%static_cast<unsigned>(n)); }
    Search(int size,unsigned seed,int target,int bound,int low) : rng(seed),k(size),targetSum(target),cap(bound),lowerCount(low) {}
    int penalty(int s,int r) const {
        int excess=std::max(0,r-cap);
        return (s<=targetSum && !r ? 9 : 0)+excess*excess;
    }
    void randomize() {
        points={0,1};present.fill(0);count.fill(0);present[0]=present[1]=1;
        while(int(points.size())<k) {
            int p=int(points.size())<lowerCount ? roll(N+1) : N+1+roll(N+1);
            if(!present[p]){points.push_back(p);present[p]=1;}
        }
        for(int x:points)for(int y:points)if(x+y<int(count.size()))++count[x+y];
        score=0;for(int s=0;s<int(count.size());++s) score+=penalty(s,count[s]);
    }
    void swap(int pos,int y,double temperature) {
        if(y<2||y>=int(present.size())||present[y]||(y<=N)!=(pos<lowerCount))return;
        int x=points[pos];
        ++epoch;std::vector<int> touched;touched.reserve(2*k);
        auto mark=[&](int s,int weight){
            if(s>=int(count.size()))return;
            if(stamp[s]!=epoch){stamp[s]=epoch;changes[s]=0;touched.push_back(s);}
            changes[s]+=weight;
        };
        for(int a:points)if(a!=x){mark(a+x,-2);mark(a+y,2);}
        mark(2*x,-1);mark(2*y,1);
        int delta=0;for(int s:touched)delta+=penalty(s,count[s]+changes[s])-penalty(s,count[s]);
        if(delta>0&&std::generate_canonical<double,53>(rng)>=std::exp(-delta/temperature))return;
        for(int s:touched)count[s]+=changes[s];
        present[x]=0;present[y]=1;points[pos]=y;score+=delta;
    }
    int propose(int pos) {
        const bool low=pos<lowerCount;
        // Repairs either a missing target or randomly explores the supplement.
        if(roll(4)==0) {
            int s=roll(targetSum+1);
            for(int t=0;t<30;++t,s=(s+1)%(targetSum+1)){
                if(count[s])continue;
                for(int h=0;h<8;++h){
                    int y=s-points[roll(k)];
                    if(y>=2&&y<int(present.size())&&(y<=N)==low&&!present[y])return y;
                }
            }
        }
        return low ? 2+roll(N-1) : N+1+roll(N+1);
    }
    int removePoint() {
        if(roll(3)==0){
            for(int j=0;j<12;++j){
                int i=2+roll(k-2),u=roll(k);
                if(points[i]+points[u]<int(count.size()) && count[points[i]+points[u]]>cap)return i;
            }
        }
        return 2+roll(k-2);
    }
    void run(int restarts,int steps,const char* target) {
        int best=10000000;
        for(int r=0;r<restarts;++r) {
            randomize();
            for(int it=0;it<steps;++it) {
                const double t=0.18+3.2*std::exp(-4.5*it/steps);
                int pos=removePoint();
                swap(pos,propose(pos),t);
                if(score<best){
                    best=score;
                    std::vector<int> saved=points;std::sort(saved.begin(),saved.end());
                    std::ofstream f(target);f<<best<<'\n';for(int p:saved)f<<p<<' ';f<<'\n';
                    if(!best)return;
                }
            }
        }
    }
};
int main(int argc,char** argv){
    if(argc!=6 && argc!=8 && argc!=9) return 2;
    Search test(std::stoi(argv[1]),std::stoul(argv[2]),argc>=8?std::stoi(argv[6]):328,argc>=8?std::stoi(argv[7]):7,argc==9?std::stoi(argv[8]):std::stoi(argv[1]));
    test.run(std::stoi(argv[3]),std::stoi(argv[4]),argv[5]);
}
