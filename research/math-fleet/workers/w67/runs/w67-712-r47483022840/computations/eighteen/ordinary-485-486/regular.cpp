#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Bits=std::uint32_t;
constexpr int n=17;
constexpr Bits full=(1u<<n)-1;
using Rows=std::array<Bits,n>;
using Counts=std::array<int,n>;
std::array<Rows,n> ordinary;
int choose[n+1][n+1];
std::uint64_t nodes=0,leaves=0,parents=0;
int first(Bits x){return std::countr_zero(x);}
int count(Bits x){return std::popcount(x);}

void visit(Bits left,const Rows &allowed,const Counts &need,const Rows &links,const std::string &word) {
    ++nodes;
    if(!left){
        ++leaves;
        for(int i=0,k=0;i<n;++i)for(int j=i+1;j<n;++j){
            for(int s=j+1;s<n;++s)std::cout<<word.at(k++);
            std::cout<<((links[i]>>j)&1);
        }
        std::cout<<'\n';
        return;
    }
    Bits exhausted=0;
    for(Bits m=left;m;m&=m-1){
        int i=first(m);
        if(need[i]==0)exhausted|=1u<<i;
    }
    Bits tight=0;
    for(Bits m=left;m;m&=m-1){
        int i=first(m),room=count(allowed[i]&left&~exhausted);
        if(need[i]<0||need[i]>room)return;
        if(need[i]&&need[i]==room)tight|=1u<<i;
    }
    int best=-1,ways=1000000;
    Bits free=0,forced=0;
    for(Bits m=left;m;m&=m-1){
        int i=first(m);
        Bits avail=allowed[i]&left&~exhausted;
        Bits req=need[i] ? (avail&tight) : 0;
        if(need[i]<count(req))return;
        int cost=choose[count(avail&~req)][need[i]-count(req)];
        if(cost<ways){ways=cost;best=i;free=avail&~req;forced=req;}
    }
    const Bits remaining=left&~(1u<<best);
    for(Bits sub=free;;sub=(sub-1)&free){
        if(count(sub)+count(forced)==need[best]){
            const Bits row=sub|forced;
            Counts next_need=need;
            Rows next_allowed=allowed,next_links=links;
            next_links[best]|=row;
            for(Bits m=row;m;m&=m-1){
                int j=first(m);
                --next_need[j];next_links[j]|=1u<<best;
                next_allowed[j]&=~(ordinary[best][j]&row);
            }
            visit(remaining,next_allowed,next_need,next_links,word);
        }
        if(!sub)break;
    }
}

int main(){
    for(int i=0;i<=n;i++){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    }
    std::string word;
    while(std::getline(std::cin,word)){
        if(word.size()!=680)throw std::runtime_error("expected 680 indicators");
        ordinary={};Counts degrees{};
        for(int i=0,z=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++,z++){
            if(word[z]=='0')continue;
            if(word[z]!='1')throw std::runtime_error("bad indicator");
            degrees[i]++;degrees[j]++;degrees[k]++;
            ordinary[i][j]|=1u<<k;ordinary[j][i]|=1u<<k;
            ordinary[j][k]|=1u<<i;ordinary[k][j]|=1u<<i;
            ordinary[i][k]|=1u<<j;ordinary[k][i]|=1u<<j;
        }
        Counts need{};Rows allowed{};bool viable=true;
        for(int i=0;i<n;++i){
            need[i]=81-degrees[i];
            if(need[i]<0||need[i]>11)viable=false;
            for(int j=0;j<n;++j)if(j!=i){
                int c=count(ordinary[i][j]);
                if(c>11)viable=false;
                if(c<11)allowed[i]|=1u<<j;
            }
        }
        ++parents;
        if(viable)visit(full,allowed,need,Rows{},word);
    }
    std::cerr<<"parents "<<parents<<" nodes "<<nodes<<" labelled_extensions "<<leaves<<'\n';
}
