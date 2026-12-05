#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// Verify a supplied postfix coverage tree without choosing a split. Each terminal
// obtains a chronological RUP hint list from original source rows and audits that list.
class OriginalVerifier {
    static constexpr int n = 278;
    using Mask = std::array<std::uint64_t,5>;
    struct Edge {int lit,row;};
    struct Long {Mask mask{};int row;};
    std::vector<std::vector<int>> db{{}};
    std::vector<Edge> fixed;
    std::array<std::vector<Edge>,n+1> pairs;
    std::vector<std::vector<Edge>> triples{(n+1)*(n+1)};
    std::vector<Long> positive;
    std::vector<int> branch;
    std::vector<std::uint16_t> ops;
    std::size_t next = 0;
    std::uint64_t leaves = 0,branches = 0,hints = 0;
    static int w(int x) {return (x-1)/64;}
    static auto b(int x) {return std::uint64_t(1)<<((x-1)%64);}
    static int index(int x,int y) {return std::min(x,y)*(n+1)+std::max(x,y);}
    [[noreturn]] static void fail(const char *m) {throw std::logic_error(m);}

    void terminal() {
        std::array<int,n+1> values{}, reason{};
        std::vector<int> reds;
        std::vector<Edge> queue;queue.reserve(1024);
        for (int l:branch) queue.push_back({l,0});
        for (auto e:fixed) queue.push_back(e);
        Mask red{},blue{};
        std::size_t q=0;
        int conflict=0;
        while (!conflict) {
            while(q<queue.size()&&!conflict) {
                auto [l,id]=queue[q++];
                int v=std::abs(l),s=l>0?1:-1;
                if(values[v]==s)continue;
                if(values[v]==-s) {if(id<=0)fail("opposite branch assumptions");conflict=id;break;}
                values[v]=s;reason[v]=id;
                if(l<0) {blue[w(v)]|=b(v);continue;}
                red[w(v)]|=b(v);
                for(auto implication:pairs[v])queue.push_back(implication);
                for(int u:reds) {
                    for(auto implication:triples[index(u,v)])queue.push_back(implication);
                }
                reds.push_back(v);
            }
            if(conflict)break;
            for(const auto &row:positive) {
                bool satisfied=false;
                for(int k=0;k<5;++k)if(row.mask[k]&red[k]){satisfied=true;break;}
                if(satisfied)continue;
                int unit=0;
                for(int k=0;k<5;++k){
                    auto free=row.mask[k]&~blue[k];
                    if(!free)continue;
                    if(unit || (free&(free-1))){unit=-1;break;}
                    unit=64*k+std::countr_zero(free)+1;
                }
                if(unit<0)continue;
                if(!unit){conflict=row.row;break;}
                queue.push_back({unit,row.row});
            }
            if(!conflict&&q==queue.size())fail("unclosed terminal under original propagation");
        }
        // Derive an explicit, dependency-ordered trace. An independent unit-chain
        // checker then starts from just the branch choices and replays its actual rows.
        std::vector<int> ordered;
        std::vector<bool> emitted(db.size());
        auto emit=[&](auto &&self,int id,int consequence)->void {
            if(!id||emitted[id])return;
            for(int l:db[id])if(l!=consequence){
                int v=std::abs(l),s=l>0?1:-1;
                if(values[v]!=-s)fail("unjustified antecedent");
                self(self,reason[v],-l);
            }
            emitted[id]=true;ordered.push_back(id);
        };
        emit(emit,conflict,0);
        if(ordered.empty())fail("empty trace");
        std::array<int,n+1> val{};
        for(int l:branch)val[std::abs(l)]=l>0?1:-1;
        for(std::size_t i=0;i<ordered.size();++i) {
            int unit=0;
            for(int l:db[ordered[i]]) {
                int v=std::abs(l),s=l>0?1:-1;
                if(val[v]==s)fail("satisfied RUP premise");
                if(val[v]==0){if(unit)fail("nonunit RUP premise");unit=l;}
            }
            if(!unit) {if(i+1!=ordered.size())fail("early conflict");}
            else {if(i+1==ordered.size())fail("unterminated trace");val[std::abs(unit)]=unit>0?1:-1;}
        }
        ++leaves;hints+=ordered.size();
    }
    void node() {
        if(!next)fail("truncated tree");
        int split=ops[--next];
        if(!split){terminal();return;}
        if(split<1||split>n||std::find(branch.begin(),branch.end(),split)!=branch.end()
            ||std::find(branch.begin(),branch.end(),-split)!=branch.end())fail("bad split");
        ++branches;
        // Reverse postfix order visits the blue successor first.
        branch.push_back(-split);node();branch.back()=split;node();branch.pop_back();
    }
public:
    void load(std::istream &in,std::istream &tree,const std::vector<int> &guard) {
        std::string hdr;std::getline(in,hdr);if(hdr!="p cnf 278 21602")fail("bad original header");
        int first;
        while(in>>first){
            std::vector<int> row;
            for(int l=first;l;){if(std::abs(l)>n)fail("out of range");row.push_back(l);if(!(in>>l))fail("row truncation");}
            int id=db.size();db.push_back(row);
            if(row.size()==1)fixed.push_back({row.front(),id});
            else if(std::all_of(row.begin(),row.end(),[](int v){return v>0;})){
                Long pr;pr.row=id;for(int v:row)pr.mask[w(v)]|=b(v);positive.push_back(pr);
            }else if(row.size()==2&&row[0]<0&&row[1]<0){
                pairs[-row[0]].push_back({row[1],id});pairs[-row[1]].push_back({row[0],id});
            }else if(row.size()==3&&row[0]<0&&row[1]<0&&row[2]<0){
                for(int i=0;i<3;++i)triples[index(-row[(i+1)%3],-row[(i+2)%3])].push_back({row[i],id});
            }else fail("unsupported original row");
        }
        if(db.size()!=21603)fail("base count");
        for(int l:guard){if(!l||std::abs(l)>n)fail("invalid guard");int id=db.size();db.push_back({l});fixed.push_back({l,id});}
        int a,b;
        while((a=tree.get())!=EOF){if((b=tree.get())==EOF)fail("unpaired op");ops.push_back(a+(b<<8));}
        next=ops.size();node();
        if(next!=0||leaves!=branches+1||ops.size()!=leaves+branches)fail("coverage mismatch");
        std::cout<<"{\"verified\":true,\"operations\":"<<ops.size()<<",\"unit_conflicts\":"<<leaves
                 <<",\"binary_resolutions\":"<<branches<<",\"original_unit_hints\":"<<hints
                 <<",\"total_hints\":"<<(hints+2*branches)<<"}\n";
    }
};
int main(int argc,char **argv) {
    if(argc<3)return 2;
    std::ifstream in(argv[1]),tree(argv[2],std::ios::binary);
    if(!in||!tree)return 2;
    std::vector<int> g;for(int i=3;i<argc;++i)g.push_back(std::stoi(argv[i]));
    OriginalVerifier verifier;verifier.load(in,tree,g);
}
