// c++ -std=c++17 -O3 native-arc-36.cpp -o arc36
// ./arc36 rows.bin closed-clauses.tsv forbidden-cells.tsv residual.tsv coverage.bin
// TSV input is a count followed by canonical d*2187+t integers per line.
// coverage.bin records, for each live row, its first viable row at each of the 36
// mandatory marks (original one-based IDs, two little-endian bytes).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

constexpr int N=2187;
std::array<int,N> neg;
int add(int a,int b){
    int c=0;
    for(int m=1;a||b;m*=3){c+=m*((a%3+b%3)%3);a/=3;b/=3;}
    return c;
}
int canon(int d,int t){
    int e=add(d,t),f=add(d,neg[t]);
    return N*std::min({d,neg[d],e,neg[e],f,neg[f]})+t;
}
struct Row {
    int support,id,geom;
    std::array<uint16_t,13> axes;
    std::array<uint16_t,4> shorts;
    std::vector<uint16_t> secants;
    std::vector<int> signs;
    std::vector<std::vector<int>> complements;
};
template<class T>bool contains(const T& v,int x){return std::binary_search(v.begin(),v.end(),x);}
int read16(const uint8_t* p){return p[0]|int(p[1])<<8;}
void write16(std::ostream& os,int x){os.put(x&255);os.put(x>>8);}
std::vector<Row> readRows(const char* path){
    std::ifstream in(path,std::ios::binary);if(!in)throw std::runtime_error("no signed native data");
    std::vector<Row> out;std::array<uint8_t,55> data{};
    std::map<std::array<uint16_t,13>,int> geom;
    while(in.read(reinterpret_cast<char*>(data.data()),data.size())){
        Row r{};int z=0;r.support=data[0];r.id=read16(&data[1]);
        for(int j=0;j<13;++j){
            int x=read16(&data[3+4*j]),t=read16(&data[5+4*j]);r.axes[j]=x;
            r.signs.push_back(canon(x,t));if(!t){if(z==4)throw std::runtime_error("too many shorts");r.shorts[z++]=x;}
        }
        std::sort(r.signs.begin(),r.signs.end());r.signs.erase(std::unique(r.signs.begin(),r.signs.end()),r.signs.end());
        if(z!=4||r.signs.size()!=7||!std::is_sorted(r.axes.begin(),r.axes.end()))throw std::runtime_error("invalid geometry");
        r.geom=geom.try_emplace(r.axes,geom.size()).first->second;
        std::set<int> shortAxes(r.shorts.begin(),r.shorts.end());shortAxes.insert(1);std::set<uint16_t> ban;
        for(int u:shortAxes)for(int v:shortAxes)if(u<v){int e=add(u,v),f=add(u,neg[v]);ban.insert(std::min(e,neg[e]));ban.insert(std::min(f,neg[f]));}
        if(std::any_of(shortAxes.begin(),shortAxes.end(),[&](int x){return ban.count(x);}))throw std::runtime_error("invalid prefiltered cap");
        r.secants.assign(ban.begin(),ban.end());out.push_back(std::move(r));
    }
    if(in.gcount()!=0||out.size()!=59984)throw std::runtime_error("bad row stream");
    return out;
}
struct ClauseBank {
    std::vector<std::vector<int>> clauses;
    std::unordered_map<int,std::vector<int>> byLiteral;
    std::unordered_set<int> unary;
    std::unordered_map<int,std::unordered_set<int>> binary;
    void addClause(std::vector<int> c){
        std::sort(c.begin(),c.end());c.erase(std::unique(c.begin(),c.end()),c.end());
        if(c.empty())throw std::runtime_error("empty clause");
        if(c.size()==1){unary.insert(c[0]);return;}
        if(c.size()==2){binary[c[0]].insert(c[1]);binary[c[1]].insert(c[0]);return;}
        int number=clauses.size();for(int k:c)byLiteral[k].push_back(number);clauses.push_back(std::move(c));
    }
    void read(const char* path){
        std::ifstream in(path);if(!in)throw std::runtime_error("missing clauses");
        int n;while(in>>n){if(n<1||n>32)throw std::runtime_error("invalid input width");std::vector<int> c(n);for(int& x:c)if(!(in>>x))throw std::runtime_error("truncated clause");addClause(std::move(c));}
    }
    bool init(Row& row) const{
        const auto& v=row.signs;std::set<int> hitting;
        for(int k:v){
            if(unary.count(k))return false;
            auto twin=binary.find(k);if(twin!=binary.end())for(int h:v)if(twin->second.count(h))return false;
            auto hit=byLiteral.find(k);if(hit!=byLiteral.end())hitting.insert(hit->second.begin(),hit->second.end());
        }
        for(int n:hitting){
            std::vector<int> rest;
            std::set_difference(clauses[n].begin(),clauses[n].end(),v.begin(),v.end(),std::back_inserter(rest));
            if(rest.empty())return false;
            row.complements.push_back(std::move(rest));
        }
        std::sort(row.complements.begin(),row.complements.end());
        row.complements.erase(std::unique(row.complements.begin(),row.complements.end()),row.complements.end());
        return true;
    }
    bool cross(const Row& a,const Row& b)const{
        for(int x:a.signs){
            auto it=binary.find(x);if(it==binary.end())continue;
            for(int y:b.signs)if(it->second.count(y))return false;
        }
        for(const auto& c:a.complements)if(std::includes(b.signs.begin(),b.signs.end(),c.begin(),c.end()))return false;
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=6)throw std::runtime_error("supply bank, clauses, unary signs, report and witness filename");
    for(int k=1;k<N;++k)neg[k]=(3-k%3)%3+3*neg[k/3];
    auto rows=readRows(argv[1]);ClauseBank c;c.read(argv[2]);c.read(argv[3]);
    std::vector<uint8_t> live(rows.size(),1);
    std::array<std::vector<int>,36> groups;
    int gcount=0;
    std::ofstream log(argv[4]);
    for(size_t i=0;i<rows.size();++i){
        Row& r=rows[i];groups[r.support].push_back(i);gcount=std::max(gcount,r.geom+1);
        if(!c.init(r)){live[i]=0;log<<"unary "<<r.support<<' '<<r.id<<'\n';}
    }
    std::vector<int16_t> intersections(gcount*gcount,-3);
    auto compatible=[&](const Row& a,const Row& b){
        int16_t& k=intersections[a.geom*gcount+b.geom];
        if(k==-3){
            uint16_t common[13];auto end=std::set_intersection(a.axes.begin(),a.axes.end(),b.axes.begin(),b.axes.end(),common);
            k=end==common?-1:end==common+1?common[0]:-2;
            intersections[b.geom*gcount+a.geom]=k;
        }
        if(k==-2)return false;
        if(k>=0&&(!contains(a.shorts,k)||!contains(b.shorts,k)))return false;
        for(int d:a.shorts)if(contains(b.secants,d))return false;
        for(int d:b.shorts)if(contains(a.secants,d))return false;
        return c.cross(a,b);
    };
    std::vector<std::array<int32_t,36>> witnesses(rows.size());for(auto& a:witnesses)a.fill(-1);
    std::vector<int> dropped;
    for(int round=1;;++round){
        dropped.clear();
        for(size_t i=0;i<rows.size();++i)if(live[i]){
            const auto& a=rows[i];
            for(int s=0;s<36;++s){
                auto& b=witnesses[i][s];
                if(s==a.support){b=i;continue;}
                if(b>=0&&live[b])continue;
                b=-1;
                for(int j:groups[s])if(live[j]&&compatible(a,rows[j])){b=j;break;}
                if(b<0){log<<"arc "<<round<<' '<<a.support<<' '<<a.id<<' '<<s<<'\n';dropped.push_back(i);break;}
            }
        }
        for(int n:dropped)live[n]=0;
        log.flush();std::cerr<<"round "<<round<<": "<<dropped.size()<<" eliminated\n";
        if(dropped.empty())break;
    }
    std::ofstream out(argv[5],std::ios::binary);
    for(size_t i=0;i<rows.size();++i)if(live[i]){
        const Row& a=rows[i];out.put(a.support);write16(out,a.id);
        for(int s=0;s<36;++s){const int j=witnesses[i][s];if(j<0||!live[j])throw std::runtime_error("missing partner");write16(out,rows[j].id);}
    }
    for(int s=0;s<36;++s){int keep=0;for(int i:groups[s])keep+=live[i];log<<"domain "<<s<<' '<<keep<<'\n';}
}
