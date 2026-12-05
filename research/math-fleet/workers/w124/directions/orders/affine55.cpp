// Complete orbit exact cover for C11 : C5 on 11 + 55 points.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using PointMap = std::array<int,66>;
using Block = std::array<int,6>;
using Mask = std::uint64_t;
using Choices = std::unordered_map<Mask,std::vector<Block>>;

struct OrbitSearch {
    std::vector<PointMap> group;
    std::array<std::array<int,66>,66> orbit{};
    int orbit_count=0;
    std::array<Block,11> small{};
    std::array<Mask,11> small_masks{};
    Choices big_a, big_b;
    std::uint64_t a_seeds=0, b_seeds=0, covers=0;
    std::string output_prefix;
    explicit OrbitSearch(std::string prefix):output_prefix(std::move(prefix)) {
        int power=1;
        for(int j=0;j<5;++j){
            for(int translation=0;translation<11;++translation){
                PointMap action{};
                for(int point=0;point<66;++point){
                    const int fibre=point/11;
                    const int target=fibre==0?0:1+(fibre-1+j)%5;
                    action[point]=target*11+(power*(point%11)+translation)%11;
                }
                group.push_back(action);
            }
            power=3*power%11;
        }
        for(auto& row:orbit)row.fill(-1);
        for(int a=0;a<66;++a)for(int b=a+1;b<66;++b){
            if(orbit[a][b]>=0)continue;
            std::set<std::array<int,2>> image;
            for(const auto& g:group){
                const int u=std::min(g[a],g[b]),v=std::max(g[a],g[b]);
                image.insert({u,v});orbit[u][v]=orbit[v][u]=orbit_count;
            }
            if(image.size()!=55)throw std::logic_error("pair stabilizer");
            ++orbit_count;
        }
        if(orbit_count!=39)throw std::logic_error("pair orbit count");
        for(int p=0;p<11;++p){
            int x=p;Block block{0,0,0,0,0,0};
            for(int j=1;j<=5;++j){block[j]=11*j+x;x=3*x%11;}
            small[p]=block;small_masks[p]=mask(block);
            if(__builtin_popcountll(small_masks[p])!=3)throw std::logic_error("small orbit");
        }
    }
    Mask mask(const Block& row)const{
        Mask value=0;
        for(int i=0;i<6;++i)for(int j=0;j<i;++j)value|=Mask(1)<<orbit[row[i]][row[j]];
        return value;
    }
    Block transform(const Block& block,const PointMap& g)const{
        Block row=block;
        for(int& v:row)v=g[v];
        std::sort(row.begin(),row.end());return row;
    }
    void add_big(Block row,bool type_a){
        if(type_a)++a_seeds;else ++b_seeds;
        const Mask entry=mask(row);
        if(__builtin_popcountll(entry)!=15)return;
        if(!type_a){
            // The 55-element action is regular on the 55 variable-fibre
            // points. Retain the least of the six images containing point 11.
            for(const auto& g:group){
                bool contains=false;
                for(int x:row)if(g[x]==11)contains=true;
                if(contains&&transform(row,g)<row)return;
            }
        }
        (type_a?big_a:big_b)[entry].push_back(row);
    }
    void remaining(Block& block,int depth,int low,bool type_a){
        if(depth==6){add_big(block,type_a);return;}
        for(int p=low;p<=66-(6-depth);++p){
            block[depth]=p;remaining(block,depth+1,p+1,type_a);
        }
    }
    void save(const std::array<int,3>& triple,const Block& a,const Block& b){
        std::set<Block> blocks;
        for(const auto& g:group){
            for(int t:triple)blocks.insert(transform(small[t],g));
            blocks.insert(transform(a,g));blocks.insert(transform(b,g));
        }
        if(blocks.size()!=143)throw std::logic_error("wrong block count");
        std::array<std::array<int,66>,66> counts{};
        for(const auto& row:blocks)for(int i=0;i<6;i++)for(int j=0;j<i;j++)++counts[row[j]][row[i]];
        for(int x=0;x<66;x++)for(int y=x+1;y<66;y++)if(counts[x][y]!=1)throw std::logic_error("bad pair");
        ++covers;
        if(covers<=50){
            std::ofstream out(output_prefix+std::to_string(covers)+".txt");
            if(!out)throw std::runtime_error("cannot save constructed design");
            for(const auto& row:blocks){
                for(int i=0;i<6;i++)out<<row[i]+1<<(i==5?'\n':' ');
            }
        }
    }
    static std::uint64_t orbit_total(const Choices& choices){
        std::uint64_t total=0;for(const auto& kv:choices)total+=kv.second.size();return total;
    }
    void run(){
        Block a{0,1,0,0,0,0},b{11,0,0,0,0,0};
        remaining(a,2,11,true);remaining(b,1,12,false);
        const Mask all=(Mask(1)<<39)-1;
        int triples=0;
        for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++){
            const Mask selected=small_masks[i]|small_masks[j]|small_masks[k];
            if(__builtin_popcountll(selected)!=9)continue;
            ++triples;
            for(const auto& item:big_a){
                if(item.first&selected)continue;
                auto hit=big_b.find(all^(selected|item.first));
                if(hit==big_b.end())continue;
                for(const auto& x:item.second)for(const auto& y:hit->second)save({i,j,k},x,y);
            }
        }
        std::cout<<"{\"group_order\":55,\"pair_orbits\":"<<orbit_count
                 <<",\"type_a_seeds\":"<<a_seeds<<",\"type_b_seeds\":"<<b_seeds
                 <<",\"packing_a_orbits\":"<<orbit_total(big_a)<<",\"packing_b_orbits\":"<<orbit_total(big_b)
                 <<",\"packing_a_masks\":"<<big_a.size()<<",\"packing_b_masks\":"<<big_b.size()
                 <<",\"small_triples\":"<<triples<<",\"exact_covers\":"<<covers<<"}\n";
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    OrbitSearch census(argv[1]);census.run();
}
