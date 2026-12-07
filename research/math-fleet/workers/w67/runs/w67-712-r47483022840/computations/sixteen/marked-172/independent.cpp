#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>

using Mask=unsigned;
constexpr int n=12, full=(1u<<n)-1;
using Rows=std::array<Mask,n>;
using Link=std::array<Rows,n>;
struct State {Rows included{},available{};};
int degree(Mask s){return std::popcount(s);}
void require(State& s,int i,int j){s.included[i]|=1u<<j;s.included[j]|=1u<<i;}
void exclude(State& s,int i,int j){s.available[i]&=~(1u<<j);s.available[j]&=~(1u<<i);}
struct Search {
    Link old{};std::array<int,n> ordinaryDegree{},lower{};int edges=0,need=0;
    std::uint64_t flags=0,nodes=0,solutions=0;
    explicit Search(const std::string& word){
        if(word.size()!=220)throw std::invalid_argument("word length");
        int at=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
            char b=word[at++];if(b=='0')continue;if(b!='1')throw std::invalid_argument("bit");
            edges++;ordinaryDegree[i]++;ordinaryDegree[j]++;ordinaryDegree[k]++;
            for(auto p:std::array<std::array<int,3>,3>{{{i,j,k},{j,k,i},{k,i,j}}}){
                old[p[0]][p[1]]|=1u<<p[2];old[p[1]][p[0]]|=1u<<p[2];
            }
        }
        need=172-edges;
    }
    void visit(State s){
        nodes++;
        for(;;){
            bool repeat=false;int used=0,possible=0;
            for(int i=0;i<n;i++){
                if(s.included[i]&~s.available[i])return;
                if(degree(s.available[i])<lower[i])return;
                used+=degree(s.included[i]);possible+=degree(s.available[i]);
            }
            if(used>2*need||possible<2*need)return;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(s.available[i]>>j&1){
                if(s.included[i]&s.included[j]&old[i][j]){
                    if(s.included[i]>>j&1)return;
                    exclude(s,i,j);repeat=true;
                }
            }
            if(repeat)continue;
            if(used==possible){solutions++;return;}
            if(used==2*need){s.available=s.included;continue;}
            if(possible==2*need){s.included=s.available;continue;}
            for(int i=0;i<n;i++)if(degree(s.available[i])==lower[i]){
                for(Mask a=s.available[i]&~s.included[i];a;a&=a-1){
                    require(s,i,std::countr_zero(a));repeat=true;
                }
            }
            if(!repeat)break;
        }
        int bestI=-1,bestJ=-1,best=-1;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((s.available[i]&~s.included[i])>>j&1){
            int rank=2*degree(old[i][j]&s.available[i]&s.available[j])
                  +2*n-degree(s.available[i])-degree(s.available[j])+lower[i]+lower[j];
            if(rank>best){best=rank;bestI=i;bestJ=j;}
        }
        if(bestI<0)throw std::logic_error("no branch");
        auto without=s;exclude(without,bestI,bestJ);visit(without);require(s,bestI,bestJ);visit(s);
    }
    void run(){
        for(int c=0;c<=n;c++)for(Mask O=0;O<=full;O++){
            if(c==n?edges!=136:edges!=133)continue;
            if(degree(O)!=(c==n?7:6)||((O>>c)&1))continue;
            bool ok=true;
            if(c<n)for(int i=0;i<n;i++)if((O>>i&1)&&(old[c][i]&O)){ok=false;break;}
            if(!ok)continue;
            State s;for(int i=0;i<n;i++)s.available[i]=full&~(1u<<i);
            for(int i=0;i<n;i++){
                int maxDeletion=c==n?132:(i==c?136:(O>>i&1)?133:132);
                lower[i]=std::max(0,172-maxDeletion-ordinaryDegree[i]);
                if(c==n&&(O>>i&1))s.available[i]&=~O;
                if(c<n&&(O>>i&1))exclude(s,i,c);
            }
            flags++;visit(s);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream f(argv[1]);if(!f)return 3;std::string word;
    std::uint64_t total=0,flags=0,nodes=0,solutions=0;
    while(std::getline(f,word)){
        Search check(word);check.run();total++;flags+=check.flags;nodes+=check.nodes;solutions+=check.solutions;
    }
    std::cout<<"parents="<<total<<" flags="<<flags<<" binary_nodes="<<nodes<<" solutions="<<solutions<<"\n";
}
