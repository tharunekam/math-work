#include "sparse_lift.hpp"
#include <unordered_map>

using Vec=std::array<int,5>;
constexpr std::array<int,6> cycle{0,3,4,1,2,5};
struct Search {
    Solve lift;
    Vec weights;
    std::vector<Vec> candidates{{0,0,0,0,0}};
    std::vector<std::uint16_t> diff;
    std::vector<std::array<std::vector<std::uint16_t>,6>> next;
    int first_kind=0,lo=0,hi=20000;
    std::array<int,6> path{};
    std::array<const Atom*,6> atom{};
    std::array<std::uint64_t,7> reached{};
    std::unordered_map<std::uint64_t,bool> partner_cache;
    std::uint64_t completed=0;
    int n=0;
    Search(const Vec& w,std::string output,int first=0,int begin=0,int end=20000):lift(std::move(output)),weights(w),first_kind(first),lo(begin),hi(end){
        for(int a=1;a<11;a++)for(int b=1;b<11;b++)for(int c=1;c<11;c++)for(int d=1;d<11;d++){
            Vec v={0,a,b,c,d};
            if(__builtin_popcount(bit(a)|bit(b)|bit(c)|bit(d))!=4)continue;
            if((a*w[1]+b*w[2]+c*w[3]+d*w[4])%11==0)candidates.push_back(v);
        }
        n=candidates.size();diff.resize(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            Mask bits=0;for(int k=0;k<5;k++)bits|=bit(mod(candidates[j][k]-candidates[i][k]));
            diff[i*n+j]=__builtin_popcount(bits)==5?full^bits:0;
        }
        for(const auto& v:lift.atlas)if(v.size()>1)throw std::logic_error("nonunique factor shape");
        next.resize(n);
        for(int i=0;i<n;i++)for(int j=1;j<n;j++){
            const auto& good=lift.atlas[between(i,j)];if(good.empty())continue;
            next[i][0].push_back(j);
            for(int k=1;k<=5;k++)if(!(good.front().internal&bit(k)))next[i][k].push_back(j);
        }
    }
    Mask between(int i,int j)const{return diff[i*n+j];}
    bool can_pair(int i,int j){
        const Mask target=between(path[i],path[j]),left=atom[i]->triple,right=atom[j]->triple;
        const std::uint64_t key=(std::uint64_t(target)<<22)|(std::uint64_t(left)<<11)|right;
        auto past=partner_cache.find(key);if(past!=partner_cache.end())return past->second;
        for(int a=0;a<11;a++){
            const Mask used=subtract(bit(a),left);
            if((used&target)!=used)continue;
            for(int b=0;b<11;b++)if((used|subtract(right,bit(b)))==target){
                partner_cache.emplace(key,true);return true;
            }
        }
        partner_cache.emplace(key,false);return false;
    }
    void complete(){
        const auto& last=lift.atlas[between(path[5],path[0])];
        if(last.empty())return;
        atom[5]=&last.front();
        if((atom[5]->internal&bit(atom[4]->size))||(atom[0]->internal&bit(atom[5]->size)))return;
        if(!can_pair(2,5))return;
        ++completed;
        for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            lift.goal[cycle[i]][cycle[j]]=between(path[i],path[j]);
        }
        for(int i=0;i<6;i++)for(int r=0;r<5;r++)lift.table[r][cycle[i]]=candidates[path[i]][r];
        lift.choose(0);
    }
    void search(int len){
        ++reached[len];
        if(len==6){complete();return;}
        const int required=len==1?0:atom[len-2]->size;
        for(int y:next[path[len-1]][required]){
            if(len==1){
                if(first_kind && candidates[y]!=Vec{0,1,2,3,first_kind})continue;
                if(!first_kind&&candidates[y][1]!=1)continue;
            }
            if(len==2&&(y<lo||y>=hi))continue;
            const auto& chosen=lift.atlas[between(path[len-1],y)];
            if(chosen.empty())continue;
            if(len>=2&&(chosen.front().internal&bit(atom[len-2]->size)))continue;
            bool ok=true;
            for(int i=0;i<len-1;i++)if(!between(path[i],y)){ok=false;break;}
            if(!ok)continue;
            path[len]=y;atom[len-1]=&chosen.front();
            if(len>=4&&!can_pair(len-4,len-1))continue;
            search(len+1);
        }
    }
    void report(){
        path[0]=0;search(1);
        std::cout<<"{\"relation\":[";
        for(int i=0;i<5;i++)std::cout<<(i?",":"")<<weights[i];
        std::cout<<"],\"first_edge_last_value\":"<<first_kind<<",\"second_vertex_low\":"<<lo<<",\"second_vertex_high\":"<<hi<<",\"admissible_nonzero_columns\":"<<n-1<<",\"partial_counts\":[";
        for(int i=1;i<=6;i++)std::cout<<(i>1?",":"")<<reached[i];
        std::cout<<"],\"closed_with_partner_witnesses\":"<<completed<<",\"verified_designs\":"<<lift.success<<"}"<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc==5){
        const int first=std::stoi(argv[2]);
        if(first!=5&&first!=6)return 2;
        Search search({0,0,0,0,0},argv[1],first,std::stoi(argv[3]),std::stoi(argv[4]));
        search.report();return 0;
    }
    if(argc!=2)return 2;
    Vec w;
    while(std::cin>>w[0]>>w[1]>>w[2]>>w[3]>>w[4]){
        std::string key=argv[1];for(int c:w)key+=std::to_string(c)+"-";
        Search search(w,key);search.report();
    }
}
