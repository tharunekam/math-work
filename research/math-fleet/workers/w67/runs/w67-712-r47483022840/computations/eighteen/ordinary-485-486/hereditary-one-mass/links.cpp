#include <tuple>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <set>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using I=std::int64_t;
using M=unsigned;
using W=std::array<I,3>;
using Triangle=std::array<W,3>;
using Rows=std::array<M,18>;
I mixed(const W& a,const W& b,const W& c,int x,int y,int z){
    return a[x]*(b[y]*c[z]+b[z]*c[y])+a[y]*(b[x]*c[z]+b[z]*c[x])+a[z]*(b[x]*c[y]+b[y]*c[x]);
}
W add(W a,W b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}

struct Problem {
    unsigned full=(1u<<18)-1;
    std::array<Rows,18> link{},compatible{};
    std::array<int,18>D{};
    std::array<std::vector<M>,18> options;
    int E=0,I1=0,I2=1,limit=2;
    std::uint64_t coeffs=0,searches=0,cells=0;
    std::array<std::array<I,3>,3> weight{};
    long long cap;
    Problem(const std::string& word){
        int ix=0;for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)for(int c=b+1;c<18;c++)if(word.at(ix++)=='1'){
            E++;D[a]++;D[b]++;D[c]++;
            for(auto [i,j,k]:{std::array{a,b,c},std::array{a,c,b},std::array{b,a,c},std::array{b,c,a},std::array{c,a,b},std::array{c,b,a}})link[i][j]|=1u<<k;
        }
        if((E!=485&&E!=486)||ix!=int(word.size()))throw std::runtime_error("skeleton");
        for(int i=0;i<18;i++){
            for(int j=0;j<18;j++)compatible[i][j]=full&~(link[i][j]|1u<<i|1u<<j);
            maximal(i,0,full^(1u<<i),0);
        }
    }
    void maximal(int i,M used,M avail,M excluded){
        if(!avail){if(!excluded)options[i].push_back(used);return;}
        int j=std::countr_zero(avail|excluded);
        for(M t=avail&~compatible[i][j];t;t&=t-1){
            M bit=t&-t;int v=std::countr_zero(bit);
            maximal(i,used|bit,avail&compatible[i][v],excluded&compatible[i][v]);
            avail^=bit;excluded|=bit;
        }
    }
    int tag(int s)const{return s==I1?0:s==I2?1:2;}
    I gain(int i,M row)const{
        const auto& w=weight[tag(i)];int a=(row>>I1)&1,b=(row>>I2)&1;
        return I(std::popcount(row)-a-b)*w[2]+a*w[0]+b*w[1];
    }
    std::pair<M,I> best(int i,M allowed)const{
        M bestrow=0;I opt=0;
        const auto& w=weight[tag(i)];
        M positive=w[2] ? full&~((1u<<I1)|(1u<<I2)) : 0;
        if(w[0])positive|=1u<<I1;
        if(w[1])positive|=1u<<I2;
        allowed&=positive;
        for(M r:options[i]){
            M s=r&allowed;I q=gain(i,s);if(q>opt){opt=q;bestrow=s;}
        }
        return {bestrow,opt};
    }
    // Does any orientation violate the coefficient bound? Intersected maximal
    // independent rows give an upper bound before enforcing antisymmetry.
    bool violates(Rows& allowed,Rows& rows,I sum){
        searches++;if(sum<=cap)return false;
        int x=-1,y=-1;I bestCost=-1;M newX=0,newY=0;I lossX=0,lossY=0;
        M matched=0;I mandatory=0;
        for(int i=0;i<18;i++)for(M t=rows[i]&~((2u<<i)-1);t;t&=t-1){
            int j=std::countr_zero(t);if(!(rows[j]>>i&1))continue;
            auto [r,a]=best(i,allowed[i]&~(1u<<j));auto [s,b]=best(j,allowed[j]&~(1u<<i));
            I u=gain(i,rows[i])-a,v=gain(j,rows[j])-b;
            M ends=(1u<<i)|(1u<<j);
            if(!(matched&ends)&&u&&v){matched|=ends;mandatory+=std::min(u,v);if(sum-mandatory<=cap)return false;}
            I criterion=100*std::min(u,v)+u+v;
            if(criterion>bestCost){bestCost=criterion;x=i;y=j;newX=r;newY=s;lossX=u;lossY=v;}
        }
        if(x<0)return true;
        M old=rows[x];allowed[x]^=1u<<y;rows[x]=newX;
        bool found=violates(allowed,rows,sum-lossX);
        rows[x]=old;allowed[x]^=1u<<y;if(found)return true;
        old=rows[y];allowed[y]^=1u<<x;rows[y]=newY;
        found=violates(allowed,rows,sum-lossY);
        rows[y]=old;allowed[y]^=1u<<x;return found;
    }
    std::map<Triangle,bool> comparison;
};


int main(int argc,char**argv){
    if(argc!=3)return 2;
    for(int f=1;f<=2;f++){
        std::ifstream file(argv[f]);std::string word;int graphs=0;
        unsigned long long centres=0,rowsets=0,seven=0,extensions=0,maxArcNodes=0;
        int minDegree=100,maxDegree=0,maxCodegree=0;
        while(std::getline(file,word)){
            Problem p(word);if(p.E!=(f==1?485:486))return 3;
            for(auto& weights:p.weight)weights.fill(1);
            Rows allowed{},rows{};I total=0;
            for(int i=0;i<18;i++){
                centres++;minDegree=std::min(minDegree,p.D[i]);maxDegree=std::max(maxDegree,p.D[i]);
                for(int j=0;j<18;j++)maxCodegree=std::max(maxCodegree,std::popcount(p.link[i][j]));
                if(p.D[i]<80||p.D[i]>(f==1?82:81)||maxCodegree>12)return 4;
                for(M set:p.options[i]){
                    rowsets++;int count=std::popcount(set);if(count>=8)return 5;
                    if(count!=7)continue;
                    seven++;
                    for(M outside=p.full&~(set|1u<<i);outside;outside&=outside-1){
                        int v=std::countr_zero(outside);extensions++;
                        if(std::popcount(set&p.link[i][v])<2)return 6;
                    }
                }
                allowed[i]=p.full^(1u<<i);auto [row,score]=p.best(i,allowed[i]);
                rows[i]=row;total+=score;
            }
            p.cap=108;if(p.violates(allowed,rows,total))return 7;
            maxArcNodes+=p.searches;graphs++;
        }
        if(graphs!=(f==1?823:16))return 8;
        std::cout<<(f==1?485:486)<<' '<<graphs<<' '<<centres<<' '<<minDegree<<' '<<maxDegree<<' '
            <<maxCodegree<<' '<<rowsets<<' '<<seven<<' '<<extensions<<' '<<maxArcNodes<<std::endl;
    }
}
