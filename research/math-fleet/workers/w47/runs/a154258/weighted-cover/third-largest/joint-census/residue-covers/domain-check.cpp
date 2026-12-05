#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Column { std::vector<std::uint16_t> label; int width; };
struct Domain { int column; std::vector<int> values; };

class Search {
public:
    std::vector<Column> columns;
    std::uint64_t nodes=0, cuts=0, fixed=0, pruned=0;
    int deepest=0;
    bool feasible(const std::vector<int>& points, std::vector<Domain> domains) {
        ++nodes;
        deepest=std::max(deepest, int(columns.size()-domains.size()));
        if ((nodes&4095)==0) std::cerr << "visited " << nodes << " cut " << cuts << " depth " << deepest << '\n';
        if (points.empty()) return true;
        if (domains.empty()) return false;
        const int n=points.size(), k=domains.size();
        std::vector<int> w(n,256), load(n), peak(k);
        std::vector<std::vector<int>> hist(k);
        for(int j=0;j<k;++j) hist[j].resize(columns[domains[j].column].width);
        std::int64_t total=std::int64_t(n)*256;
        for(int iter=0;iter<18;++iter) {
            std::int64_t cap=0;
            std::fill(load.begin(),load.end(),0);
            for(int j=0;j<k;++j) {
                const auto& col=columns[domains[j].column]; auto& h=hist[j];
                std::fill(h.begin(),h.end(),0);
                for(int i=0;i<n;++i) h[col.label[points[i]]]+=w[i];
                int best=domains[j].values.front();
                for(int v:domains[j].values) if(h[v]>h[best]) best=v;
                peak[j]=h[best];cap+=peak[j];
                for(int i=0;i<n;++i) load[i]+=col.label[points[i]]==best;
            }
            if(cap<total) {++cuts;return false;}
            std::vector<int> forced;
            for(int j=0;j<k;++j) {
                // A class below the threshold leaves too much weight for all other maxima.
                // Zero columns can be omitted completely on these residual rows.
                const auto need=total-cap+peak[j];
                auto& ds=domains[j].values;
                const auto size=ds.size();
                ds.erase(std::remove_if(ds.begin(),ds.end(),[&](int v){
                    return hist[j][v]<need || (hist[j][v]==0 && peak[j]>0);
                }),ds.end());
                pruned+=size-ds.size();
                if(ds.empty()){++cuts;return false;}
                if(peak[j]==0 || ds.size()==1) forced.push_back(j);
            }
            if(!forced.empty()){
                // Every feasible cover can simultaneously use these forced or inert columns.
                std::vector<char> taken(k); for(int j:forced)taken[j]=true;
                std::vector<int> rem;rem.reserve(n);
                for(int p:points){
                    bool covered=false;
                    for(int j:forced) if(columns[domains[j].column].label[p]==domains[j].values.front()){
                        covered=true;break;
                    }
                    if(!covered)rem.push_back(p);
                }
                std::vector<Domain> free;
                for(int j=0;j<k;++j) if(!taken[j])free.push_back(std::move(domains[j]));
                fixed+=forced.size();
                return feasible(rem,std::move(free));
            }
            if(iter==17 || (iter==0 && cap>2*total))break;
            total=0;
            for(int i=0;i<n;++i) {
                if(load[i]==0)w[i]=std::min(4096,w[i]+std::max(1,w[i]/4));
                if(load[i]>1)w[i]=std::max(4,4*w[i]/(3+load[i]));
                total+=w[i];
            }
        }
        int pivot=0;
        for(int j=1;j<k;++j) {
            const auto m=domains[j].values.size(),old=domains[pivot].values.size();
            if(m<old || (m==old && peak[j]>peak[pivot]))pivot=j;
        }
        Domain split=std::move(domains[pivot]);domains.erase(domains.begin()+pivot);
        std::vector<int> child;child.reserve(n);
        for(int v:split.values) {
            child.clear();
            for(int p:points)if(columns[split.column].label[p]!=v)child.push_back(p);
            if(feasible(child,domains))return true;
        }
        return false;
    }
};

int main(int argc,char** argv){
    if(argc!=2)return 2;
    std::ifstream in(argv[1],std::ios::binary);in.exceptions(std::ios::badbit|std::ios::failbit);
    auto u32=[&](){std::uint32_t x;in.read(reinterpret_cast<char*>(&x),sizeof(x));return x;};
    const int n=u32(), k=u32();if(n<=0||n>=65536||k<=0||k>1000)throw std::runtime_error("invalid dimensions");
    Search s;std::vector<Domain> ds;
    for(int j=0;j<k;++j){
        int width=u32();if(width<=0||width>n)throw std::runtime_error("invalid width");
        Column c{std::vector<std::uint16_t>(n),width};in.read(reinterpret_cast<char*>(c.label.data()),2*n);
        if(*std::max_element(c.label.begin(),c.label.end())>=width)throw std::runtime_error("invalid label");
        s.columns.push_back(std::move(c));Domain d{j,std::vector<int>(width)};std::iota(d.values.begin(),d.values.end(),0);ds.push_back(std::move(d));
    }
    if(in.rdbuf()->sgetc()!=std::char_traits<char>::eof())throw std::runtime_error("extra records");
    std::vector<int> pts(n);std::iota(pts.begin(),pts.end(),0);
    bool answer=s.feasible(pts,std::move(ds));
    std::cout<<"{\"samples\":"<<n<<",\"core\":"<<k<<",\"feasible\":"<<(answer?"true":"false")
             <<",\"nodes\":"<<s.nodes<<",\"cuts\":"<<s.cuts<<",\"forced\":"<<s.fixed
             <<",\"pruned\":"<<s.pruned<<",\"max_depth\":"<<s.deepest<<"}\n";
}
