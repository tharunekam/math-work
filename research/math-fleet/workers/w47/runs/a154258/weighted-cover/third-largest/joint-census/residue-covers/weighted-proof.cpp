#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Col { int w; std::vector<uint16_t> a; };
struct Solver {
    std::vector<Col> cols;
    std::set<std::string> settled;
    std::ofstream log;
    int rounds=100;
    uint64_t cuts=0,splits=0,previous=0;
    std::string key(const std::vector<int>& prefix){
        std::string r;for(int x:prefix){if(!r.empty())r+='.';r+=std::to_string(x);}return r;
    }
    void record(const std::string& p,const std::string& status){
        log <<p<<' '<<status<<'\n';log.flush();
    }
    bool certify(const std::vector<int>& rows,std::vector<int>& path) {
        const std::string p=key(path);
        if(settled.count(p)){++previous;return true;}
        const int n=rows.size(),d=path.size(),k=cols.size();
        if(n==0)return false;
        if(d==k){record(p,"cut no_remaining_column");settled.insert(p);return true;}
        std::vector<std::vector<uint16_t>> maps(k-d);
        std::vector<std::vector<uint32_t>> h(k-d);
        for(int j=d;j<k;j++){
            auto& a=maps[j-d];a.reserve(n);for(int r:rows)a.push_back(cols[j].a[r]);
            h[j-d].resize(cols[j].w);
        }
        std::vector<uint32_t> w(n,256);std::vector<uint16_t> load(n);
        std::vector<char> allowed(cols[d].w,1);
        for(int i=0;i<rounds;i++){
            std::fill(load.begin(),load.end(),0);int64_t cap=0,firstPeak=0;
            const int64_t total=std::accumulate(w.begin(),w.end(),int64_t(0));
            for(int j=d;j<k;j++){
                auto& freq=h[j-d];auto& value=maps[j-d];std::fill(freq.begin(),freq.end(),0);
                for(int r=0;r<n;r++) freq[value[r]]+=w[r];
                int best=-1;uint32_t peak=0;
                for(int v=0;v<int(freq.size());v++){
                    if(j==d&&!allowed[v])continue;
                    if(best<0||freq[v]>peak){best=v;peak=freq[v];}
                }
                if(best<0){++cuts;record(p,"cut no_allowed_class");settled.insert(p);return true;}
                cap+=peak;if(j==d)firstPeak=peak;
                for(int r=0;r<n;r++)load[r]+=(value[r]==best);
            }
            if(cap<total){
                ++cuts;record(p,"cut "+std::to_string(i)+" "+std::to_string(cap)+" "+std::to_string(total));
                settled.insert(p);return true;
            }
            for(int v=0;v<int(allowed.size());v++)if(allowed[v]&&cap-firstPeak+h[0][v]<total)allowed[v]=0;
            double eta=i<18?0.22:i<40?0.13:i<85?0.075:0.045;
            std::array<double,120> multiplier{};for(int l=0;l<int(multiplier.size());l++)multiplier[l]=std::exp(eta*(1-l));
            int64_t sum=0;
            for(int r=0;r<n;r++){
                double factor=load[r]<multiplier.size()?multiplier[load[r]]:std::exp(eta*(1-load[r]));
                w[r]=std::clamp<long>(std::lround(w[r]*factor),1,60000);sum+=w[r];
            }
            if(sum<50LL*n || sum>1500LL*n)for(auto& value:w)value=std::clamp<long>(std::lround(double(value)*256*n/sum),1,60000);
        }
        std::vector<int> options;
        for(int v=0;v<int(allowed.size());v++)if(allowed[v]&&h.front()[v]>0)options.push_back(v);
        if(options.empty()){
            // If all supported allowed labels miss all rows, the next column is inert.
            auto first=std::find(allowed.begin(),allowed.end(),char(1));
            if(first!=allowed.end())options.push_back(first-allowed.begin());
        }
        ++splits;
        // All still-possible zero-hit choices are dominated if any supported choice hits a row.
        std::vector<std::vector<uint16_t>>().swap(maps);std::vector<std::vector<uint32_t>>().swap(h);
        for(int v:options) {
            std::vector<int> rem;rem.reserve(n);
            for(int r:rows)if(cols[d].a[r]!=v)rem.push_back(r);
            path.push_back(v);if(!certify(rem,path))return false;path.pop_back();
        }
        record(p,"done "+std::to_string(options.size()));settled.insert(p);return true;
    }
};
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    std::ifstream in(argv[1],std::ios::binary);in.exceptions(std::ios::badbit|std::ios::failbit);
    auto u32=[&](){uint32_t v;in.read(reinterpret_cast<char*>(&v),4);return v;};
    int n=u32(),k=u32();if(n!=24576||k!=108)throw std::runtime_error("unexpected matrix");
    Solver s;
    for(int j=0;j<k;j++){int w=u32();if(w<1||w>n)throw std::runtime_error("bad column");Col c{w,std::vector<uint16_t>(n)};in.read(reinterpret_cast<char*>(c.a.data()),2*n);if(*std::max_element(c.a.begin(),c.a.end())>=w)throw std::runtime_error("bad label");s.cols.push_back(std::move(c));}
    if(in.rdbuf()->sgetc()!=std::char_traits<char>::eof())throw std::runtime_error("extra matrix bytes");
    std::ifstream old(argv[3]);std::string line;
    while(std::getline(old,line)){std::istringstream l(line);std::string p,tag,x;if(l>>p>>tag>>x && (tag=="cut"||tag=="done"))s.settled.insert(p);}
    s.log.open(argv[3],std::ios::app);
    int v=std::stoi(argv[2]);if(s.cols[0].w!=3||v<0||v>2)throw std::runtime_error("fixed root label");
    std::vector<int> path{v},initial;
    for(int i=0;i<n;i++)if(s.cols[0].a[i]!=v)initial.push_back(i);
    bool proved=s.certify(initial,path);
    std::cout<<"{\"first_label\":"<<v<<",\"uncoverable\":"<<(proved?"true":"false")<<",\"new_cuts\":"<<s.cuts<<",\"new_branches\":"<<s.splits<<",\"resumed\":"<<s.previous<<"}\n";
}

