// Repair individual secants after dropping the imposed symmetry. The singleton
// direction 66 is allowed in the three free slots. Every retained anchor is fixed.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using Row=std::array<int,6>;
using Key=std::array<int,12>;
Key keys(const Row &r){
    Key a{};int n=0;
    for(int j=3;j<6;++j)for(int i=0;i<j;++i)a[n++]=66*std::min(r[i],r[j])+std::max(r[i],r[j]);
    assert(n==12);return a;
}
bool valid(const Row &r){
    int gs=1<<(r[0]/13);
    for(int j=3;j<6;++j){
        int k=1<<(r[j]/13);if(gs&k)return false;gs|=k;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=6)return 2;
    std::ifstream src(argv[1]);std::vector<Row> best; Row base{};
    while(src>>base[0]>>base[1]>>base[2]>>base[3]>>base[4]>>base[5]){
        for(auto&x:base)--x;
        for(int t=0;t<13;++t){
            Row r=base;for(auto &x:r)x=x==65?65:13*(x/13)+(x%13+t)%13;
            assert(valid(r));best.push_back(r);
        }
    }
    assert(best.size()==130);
    std::mt19937 rng(std::stoul(argv[2]));int rounds=std::stoi(argv[3]),steps=std::stoi(argv[4]);
    std::uniform_real_distribution<double> unif;int record=2000;
    for(int round=0;round<rounds&&record;++round){
        auto s=best;
        std::array<int,66*66> cnt{};int score=0;
        auto add=[&](const Key &v){for(int x:v)score+=cnt[x]++;};
        auto del=[&](const Key &v){for(int x:v)score-=--cnt[x];};
        for(auto&r:s)add(keys(r));
        for(int it=0;it<steps&&score;++it){
            int a=rng()%130,b=(a+1+rng()%129)%130;
            if(rng()%12!=0)for(int n=0;n<30;++n){auto v=keys(s[a]);if(std::any_of(v.begin(),v.end(),[&](int k){return cnt[k]>1;}))break;a=rng()%130;}
            b=(a+1+rng()%129)%130;
            int j=3+rng()%3, k=3+rng()%3;
            Row ra=s[a],rb=s[b];bool two=false;
            switch(rng()%10){
            case 0:case 1:case 2:case 3:case 4:ra[j]=rng()%66;break;
            case 5:case 6:ra[j]=ra[j]==65?rng()%65:13*(ra[j]/13)+rng()%13;break;
            case 7:ra[j]=65;break;
            default:two=true;std::swap(ra[j],rb[k]);
            }
            if(!valid(ra)||(two&&!valid(rb))||(ra==s[a]&&(!two||rb==s[b])))continue;
            auto oa=keys(s[a]),na=keys(ra),ob=keys(s[b]),nb=keys(rb);
            int before=score;del(oa);if(two)del(ob);add(na);if(two)add(nb);
            double temp=(round%4==0?0.39:0.25)*std::exp(-3.5*double(it)/steps)+0.015;
            if(score>before&&unif(rng)>=std::exp((before-score)/temp)){
                del(na);if(two)del(nb);add(oa);if(two)add(ob);continue;
            }
            s[a]=ra;if(two)s[b]=rb;
            if(score<record){
                record=score;best=s;
                std::ofstream out(argv[5]);
                for(auto&r:s){for(int q=0;q<6;++q)out<<(q?" ":"")<<r[q]+1;out<<'\n';}
                std::cout<<round<<" "<<it<<" "<<score<<std::endl;
            }
        }
    }
}
