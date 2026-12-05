// Add a six-block when the residual neighbors of EVERY point still admit a pencil.
#define main standalone_checker
#include "pencil-test.cpp"
#undef main
#include <map>
#include <numeric>
#include <set>
struct Positive {
    std::mt19937 rng;
    std::string prefix;
    std::vector<Row> rows;
    std::array<std::vector<Row>,66> pencils;
    unsigned steps=0,attempted=0;
    Positive(int seed,std::string output):rng(seed),prefix(output){}
    bool new_pencils(const Row *extra,std::array<std::vector<Row>,66> &next){
        std::vector<Row> trial=rows;if(extra)trial.push_back(*extra);
        Trial t(trial);
        std::vector<int> order(66);std::iota(order.begin(),order.end(),0);
        std::shuffle(order.begin(),order.end(),rng);
        for(int p:order){
            bool valid=extra!=nullptr;
            std::vector<Row> retained;
            if(extra){
                for(auto b:pencils[p]){
                    if(b==*extra)continue;
                    int a=0,y=0,x=0;for(int v:b){a+=std::binary_search(extra->begin(),extra->end(),v);x+=group(v)==0;y+=group(v)==1;}
                    int type=x&&y?2:(x?0:1);
                    if(a>=2 || (!x&&!y))valid=false;
                    for(int v:b)if(t.caps[v][type]<=0)valid=false;
                    retained.push_back(b);
                }
                if(int(retained.size())!=count(t.neighbors[p])/5)valid=false;
            }
            if(valid){next[p]=retained;continue;}
            int status=0;
            for(int r=0;r<5;++r){status=t.run(p,r?1700:300,rng());if(status>=0)break;}
            if(status!=1)return false;
            for(int id:t.chosen){
                Row b{};int j=0;b[j++]=p;
                for(Mask z=t.pool[id].mask;z;z&=z-1)b[j++]=first(z);
                std::sort(b.begin(),b.end());next[p].push_back(b);
            }
        }
        return true;
    }
    void save(){
        std::string root=prefix+std::to_string(rows.size());
        std::ofstream f(root+".txt"),g(root+"-pencils.txt");
        for(auto b:rows){for(int i=0;i<6;++i)f<<(i?" ":"")<<b[i]+1;f<<'\n';}
        for(int p=0;p<66;++p)for(auto b:pencils[p]){
            g<<p+1;for(int q:b)if(q!=p)g<<' '<<q+1;g<<'\n';
        }
        f.close();g.close();if(!f||!g)std::exit(4);
        std::cout<<"rows "<<rows.size()<<" attempts "<<attempted<<'\n'<<std::flush;
    }
    void run(const std::string&input,int limit){
        std::ifstream f(input);Row b;
        while(f>>b[0]){for(int i=1;i<6;++i)f>>b[i];for(int &q:b)--q;std::sort(b.begin(),b.end());rows.push_back(b);}
        if(!new_pencils(nullptr,pencils)){std::cout<<"seed pencil search budget exhausted\n";return;}
        save();
        for(int n=0;n<limit;++n){
            std::map<Row,int> freq;for(auto &family:pencils)for(auto r:family)++freq[r];
            std::vector<Row> options;for(const auto &entry:freq)options.push_back(entry.first);
            std::shuffle(options.begin(),options.end(),rng);
            std::stable_sort(options.begin(),options.end(),[&](const Row&a,const Row&b){return freq[a]>freq[b];});
            bool success=false;
            for(int i=0;i<std::min<int>(options.size(),600);++i){
                ++attempted;
                std::array<std::vector<Row>,66> next;
                if(new_pencils(&options[i],next)){
                    rows.push_back(options[i]);pencils=std::move(next);save();success=true;break;
                }
            }
            if(!success)break;
        }
    }
};
int main(int argc,char **argv){
    if(argc!=5)return 2;Positive p(std::stoul(argv[2]),argv[4]);p.run(argv[1],std::stoi(argv[3]));return 0;
}
