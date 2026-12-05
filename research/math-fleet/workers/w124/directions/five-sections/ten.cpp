// Ten cyclic secant orbits, two for each of five prescribed STS(13)s.
// Score zero gives 130 direction blocks carrying ten disjoint signed sections.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
using Row = std::array<int,6>;
using Key = std::array<int,12>;
using State = std::array<Row,10>;
Key keys(const Row &row){
    Key res{}; int n=0;
    for(int i=0;i<6;++i)for(int j=i+1;j<6;++j){
        int a=row[i],b=row[j]; if(a/13==b/13)continue;
        if(a>b)std::swap(a,b);
        res[n++]=(5*(a/13)+b/13)*13+((b%13-a%13+13)%13);
    }
    assert(n==12);return res;
}
bool valid(const Row &r){
    unsigned groups=1u<<(r[0]/13);
    for(int j=3;j<6;++j){
        unsigned bit=1u<<(r[j]/13);
        if(groups&bit)return false;
        groups|=bit;
    }
    return true;
}
int main(int argc,char **argv){
    if(argc<5||argc>6)return 2;
    std::mt19937 rng(std::stoul(argv[1]));
    int rounds=std::stoi(argv[2]),steps=std::stoi(argv[3]),record=150;
    std::uniform_real_distribution<double> unif;
    State best{};
    for(int r=0;r<10;++r){
        const auto tri=r%2?std::array<int,3>{0,2,7}:std::array<int,3>{0,1,4};
        for(int j=0;j<3;++j)best[r][j]=13*(r/2)+tri[j];
        do{for(int j=3;j<6;++j)best[r][j]=rng()%65;}while(!valid(best[r]));
    }
    if(argc==6){
        std::ifstream f(argv[5]);for(auto &r:best)for(int &x:r){if(!(f>>x))return 3;--x;}
        for(auto&r:best)assert(valid(r));
    }
    for(int round=0;round<rounds && record;++round){
        State s=best;
        std::array<int,325> c{};
        int score=0;
        auto add=[&](const Key &k){for(int x:k)score+=c[x]++;};
        auto erase=[&](const Key &k){for(int x:k)score-=--c[x];};
        for(const auto &row:s)add(keys(row));
        for(int i=0;i<steps&&score;++i){
            int a=rng()%10, b=(a+1+rng()%9)%10, j=3+rng()%3, k=3+rng()%3;
            if(rng()%5!=0) {
                // Bias a move towards one row involved in a current pair clash.
                for(int t=0;t<5;++t){auto v=keys(s[a]);if(std::any_of(v.begin(),v.end(),[&](int x){return c[x]>1;}))break;a=rng()%10;}
                b=(a+1+rng()%9)%10;
            }
            Row ra=s[a], rb=s[b];
            bool two=false;
            switch(rng()%10){
            case 0:case 1:case 2:case 3:ra[j]=13*(ra[j]/13)+rng()%13;break;
            case 4:ra[j]=13*(rng()%5)+ra[j]%13;break;
            case 5:case 6:ra[j]=rng()%65;break;
            case 7:{int diff=ra[j]%13-ra[k]%13;ra[j]-=diff;ra[k]+=diff;break;}
            case 8:{two=true;int diff=ra[j]%13-rb[k]%13;ra[j]-=diff;rb[k]+=diff;break;}
            default:two=true;std::swap(ra[j],rb[k]);
            }
            if(!valid(ra)||(two&&!valid(rb))||(ra==s[a]&&(!two||rb==s[b])))continue;
            int before=score;
            auto oa=keys(s[a]),na=keys(ra),ob=keys(s[b]),nb=keys(rb);
            erase(oa);if(two)erase(ob);add(na);if(two)add(nb);
            double temp=(round==0?1.2:(round%4==0?0.83:0.49))*std::exp(-2.6*double(i)/steps)+0.03;
            if(score>before && unif(rng)>=std::exp((before-score)/temp)){
                erase(na);if(two)erase(nb);add(oa);if(two)add(ob);continue;
            }
            s[a]=ra;if(two)s[b]=rb;
            if(score<record){
                record=score;best=s;
                std::ofstream out(argv[4]);
                for(const auto &r:s){for(int z=0;z<6;++z)out<<(z?" ":"")<<1+r[z];out<<'\n';}
                std::cout<<round<<" "<<i<<" "<<record<<std::endl;
            }
        }
    }
}
