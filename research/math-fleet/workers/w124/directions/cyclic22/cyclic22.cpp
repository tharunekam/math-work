// Assemble cyclic 22-point fibres from four translates of cross-difference
// sets on each pair of fibres, then enforce the three triangle equations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int n=22, count=1920;
using Mask=std::uint32_t;
constexpr Mask full=(Mask(1)<<n)-1;
using Shape=std::array<int,8>;
using Offsets=std::array<int,4>;
using Block=std::array<int,6>;

Mask rotate(Mask x,int t) {
    return ((x<<t)|(x>>(n-t)))&full;
}
int mod(int v) {return (v%22+22)%22;}
struct Census {
    std::array<Shape,count> records{};
    std::array<std::array<int,count>,60> action{};
    std::array<int,count> normalizer{};
    std::array<std::vector<int>,count> edges{};
    std::array<bool,count> representative{};
    std::map<std::pair<int,int>,std::vector<Offsets>> offset_cache;
    std::string prefix;
    std::uint64_t compatible=0,tests=0,triangles=0,checks=0,solutions=0;
    explicit Census(std::string path):prefix(std::move(path)){
        for(auto& r:records)for(int& x:r)if(!(std::cin>>x))throw std::runtime_error("missing shape");
        for(auto& g:action)for(int& x:g)if(!(std::cin>>x))throw std::runtime_error("missing action");
        for(int i=0;i<count;i++){
            if(!(std::cin>>normalizer[i]))throw std::runtime_error("missing normalizer");
            representative[action[normalizer[i]][i]]=true;
        }
    }
    std::vector<Offsets> align(int x,int y,bool first_only)const{
        // The first row has 4+2 points, the others have 2+2 points.
        std::array<std::array<Mask,n>,4> shifts{};
        for(int j=0;j<4;j++){
            Mask base=0;
            for(int k=0;k<(j==0?4:2);k++)for(int l=0;l<2;l++){
                const int left=j==0?records[x][k]:(k==0?0:records[x][4+j]);
                const int right=l==0?0:records[y][4+j];
                base|=Mask(1)<<mod(right-left);
            }
            if(__builtin_popcount(base)!=(j==0?8:4))return {};
            for(int t=0;t<n;t++)shifts[j][t]=rotate(base,t);
        }
        std::vector<Offsets> answers;
        const Mask anchor=shifts[0][0];
        for(int i=0;i<n;i++){
            const Mask a=shifts[1][i];if(anchor&a)continue;
            for(int j=0;j<n;j++){
                const Mask b=shifts[2][j];if((anchor|a)&b)continue;
                for(int k=0;k<n;k++){
                    const Mask c=shifts[3][k];if((anchor|a|b)&c)continue;
                    Mask absent=full^(anchor|a|b|c);
                    if(absent!=rotate(absent,11))continue;
                    const int z=__builtin_ctz(absent);
                    for(int t:{mod(-z),mod(11-z)}){
                        answers.push_back({t,mod(i+t),mod(j+t),mod(k+t)});
                        if(first_only)return answers;
                    }
                }
            }
        }
        return answers;
    }
    const std::vector<Offsets>& offsets(int a,int b){
        auto key=std::make_pair(a,b);
        auto found=offset_cache.find(key);
        if(found==offset_cache.end())found=offset_cache.emplace(key,align(a,b,false)).first;
        return found->second;
    }
    void output(std::array<int,3> vertices,std::array<Offsets,3> alignments){
        std::vector<Block> base{{0,11,22,33,44,55}};
        for(int i=0;i<3;i++){
            int j=(i+1)%3;
            Block row{};
            for(int k=0;k<4;k++)row[k]=22*i+records[vertices[i]][k];
            row[4]=22*j+alignments[i][0];
            row[5]=22*j+mod(alignments[i][0]+records[vertices[j]][4]);
            base.push_back(row);
        }
        for(int d=1;d<=3;d++){
            int start=0;Block row{};
            for(int fibre=0;fibre<3;fibre++){
                row[2*fibre]=22*fibre+start;
                row[2*fibre+1]=22*fibre+mod(start+records[vertices[fibre]][4+d]);
                start=mod(start+alignments[fibre][d]);
            }
            if(start)throw std::logic_error("triangle consistency");
            base.push_back(row);
        }
        std::set<Block> developed;
        for(auto r:base)for(int t=0;t<22;t++){
            Block shifted=r;
            for(int& p:shifted)p=22*(p/22)+mod(p%22+t);
            std::sort(shifted.begin(),shifted.end());developed.insert(shifted);
        }
        if(developed.size()!=143)throw std::logic_error("wrong cardinality");
        std::array<std::array<int,66>,66> used{};
        for(auto r:developed)for(int j=0;j<6;j++)for(int k=0;k<j;k++)++used[r[k]][r[j]];
        for(int x=0;x<66;x++)for(int y=x+1;y<66;y++)if(used[x][y]!=1)throw std::logic_error("invalid design");
        ++solutions;
        if(solutions<=50){
            std::ofstream out(prefix+std::to_string(solutions)+".txt");
            if(!out)throw std::runtime_error("cannot save construction");
            for(auto r:developed)for(int k=0;k<6;k++)out<<r[k]+1<<(k<5?' ':'\n');
        }
    }
    void run(){
        // A simultaneous multiplier and permutation of the three dense rows
        // preserves pair compatibility. Expand the reduced edge table exactly.
        std::array<std::vector<unsigned char>,count> reduced;
        for(int x=0;x<count;x++)if(representative[x]){
            reduced[x].resize(count);
            for(int y=0;y<count;y++){++tests;reduced[x][y]=!align(x,y,true).empty();}
        }
        for(int x=0;x<count;x++)for(int y=0;y<count;y++){
            const int g=normalizer[x];
            if(reduced[action[g][x]][action[g][y]]){edges[x].push_back(y);++compatible;}
        }
        std::cerr<<"{\"reduced_pairs\":"<<tests<<",\"oriented_edges\":"<<compatible<<"}"<<std::endl;
        // The same global normalizer allows the first fibre shape to be
        // canonical even though offsets themselves are tested in full.
        for(int x=0;x<count;x++)if(representative[x]){
            for(int y:edges[x])for(int z:edges[y]){
                if(!std::binary_search(edges[z].begin(),edges[z].end(),x))continue;
                ++triangles;
                auto& ab=offsets(x,y);auto& bc=offsets(y,z);auto& ca=offsets(z,x);
                for(const auto& u:ab)for(const auto& v:bc)for(const auto& w:ca){
                    ++checks;
                    bool ok=true;
                    for(int d=1;d<=3;d++)if(mod(u[d]+v[d]+w[d]))ok=false;
                    if(ok)output({x,y,z},{u,v,w});
                }
            }
        }
        std::cout<<"{\"fibre_shapes\":1920,\"reduced_pairs\":"<<tests<<",\"oriented_edges\":"<<compatible
                 <<",\"canonical_first_fibre_triangles\":"<<triangles<<",\"offset_tests\":"<<checks
                 <<",\"verified_designs\":"<<solutions<<"}"<<std::endl;
    }
};
int main(int argc,char** argv){if(argc!=2)return 2;Census census(argv[1]);census.run();}
