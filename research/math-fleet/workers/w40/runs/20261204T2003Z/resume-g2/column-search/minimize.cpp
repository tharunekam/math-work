// Minimize the clause set of each reflected pair while checking every branch of its supplied tree.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Row { std::array<int,4> a{}; int size=0; };
using std::vector;

struct Case {
    vector<Row> rows;
    vector<vector<int>> occ;
    vector<int> units, given, tree, end, trail;
    vector<unsigned char> on;
    vector<signed char> values;
    int head=0, runs=0;
    explicit Case(int n) : occ(2*n+2), values(n+1) {}
    static int key(int l){return 2*std::abs(l)+(l>0);}
    int parse(int i) {
        if(i>=int(tree.size()))throw std::runtime_error("incomplete tree");
        int j=i+1;
        if(tree[i]){j=parse(j);j=parse(j);}
        return end[i]=j;
    }
    bool assign(int l) {
        const int s=l>0?1:-1,v=std::abs(l);
        if(values[v])return values[v]==s;
        values[v]=s;trail.push_back(l);return true;
    }
    bool propagate() {
        while(head<int(trail.size())){
            const int l=trail[head++];
            for(int j:occ[key(-l)]){
                if(!on[j]) continue;
                int left=0,remaining=0;bool sat=false;
                for(int k=0;k<rows[j].size;k++){
                    int x=rows[j].a[k],v=values[std::abs(x)];
                    if(!v){remaining=x;if(++left>=2)break;}
                    else if((v>0)==(x>0)){sat=true;break;}
                }
                if(sat||left>=2)continue;
                if(!left||!assign(remaining))return false;
            }
        }
        return true;
    }
    void reset(int keep) {
        while(int(trail.size())>keep){values[std::abs(trail.back())]=0;trail.pop_back();}
        head=keep;
    }
    bool closed(int i) {
        if(!propagate())return true;
        if(!tree[i])return false;
        const int keep=int(trail.size());
        bool a=!assign(tree[i])||closed(i+1);reset(keep);
        if(!a)return false;
        bool b=!assign(-tree[i])||closed(end[i+1]);reset(keep);return b;
    }
    bool trial(){
        ++runs;reset(0);
        for(int x:given)if(!assign(x))return true;
        for(int j:units)if(on[j]&&!assign(rows[j].a[0]))return true;
        return closed(0);
    }
    void minimize(int smallest){
        if(!trial())throw std::runtime_error("starting certificate failed");
        int stride=1;
        while(2*stride<int(rows.size()))stride*=2;
        for(;stride>=smallest;stride/=2){
            for(int start=0;start<int(rows.size());start+=stride){
                vector<int> removed;
                for(int j=start;j<std::min(int(rows.size()),start+stride);j++)
                    if(on[j]){on[j]=false;removed.push_back(j);}
                if(!removed.empty()&&!trial())for(int j:removed)on[j]=true;
            }
        }
        if(!trial())throw std::runtime_error("minimized certificate failed");
    }
};

int main(int argc,char**argv) {
    if(argc!=8)return 2;
    std::ifstream cnf(argv[1]),claims(argv[2]),trees(argv[3]),sets(argv[4]);
    std::ofstream out(argv[5]); std::ofstream log(argv[6]); const int smallest=std::stoi(argv[7]);
    std::string line,clam,tr,cs;vector<Row> base;int n=0;
    while(std::getline(cnf,line)){
        if(line.empty()||line[0]=='c')continue;
        std::istringstream s(line);
        if(line[0]=='p'){std::string a,b;s>>a>>b>>n;continue;}
        Row row;for(int l;s>>l&&l;){if(row.size==4)throw std::runtime_error("row width");row.a[row.size++]=l;}
        base.push_back(row);
    }
    int index=0,total=0,saved=0;
    while(std::getline(claims,clam)&&std::getline(trees,tr)&&std::getline(sets,cs)){
        Case c(n);std::istringstream a(clam),t(tr),r(cs);std::string u,v,p,q,x,y;int ignored,z;
        a>>u>>v;t>>p>>q>>ignored>>ignored;r>>x>>y>>ignored>>ignored;
        if(u!=p||v!=q||u!=x||v!=y)throw std::runtime_error("cell keys");
        while(a>>z)c.given.push_back(z);
        while(t>>z)c.tree.push_back(z);
        c.end.resize(c.tree.size());if(c.parse(0)!=int(c.tree.size()))throw std::runtime_error("surplus tree token");
        vector<int> ids;
        while(r>>z){
            int j=ids.size();ids.push_back(z);Row row=base.at(z);c.rows.push_back(row);
            if(row.size==1)c.units.push_back(j);
            for(int k=0;k<row.size;k++)c.occ[c.key(row.a[k])].push_back(j);
        }
        c.on.assign(ids.size(),true);c.minimize(smallest);int kept=0;
        for(size_t j=0;j<ids.size();j++)if(c.on[j]){if(kept++)out<<' ';out<<ids[j];}
        out<<'\n';log<<index<<' '<<ids.size()<<' '<<kept<<' '<<c.runs<<'\n';
        total+=ids.size();saved+=ids.size()-kept;++index;
        if(index%100==0){out.flush();log.flush();}
    }
    std::cout<<index<<" cases; "<<total<<" original; "<<saved<<" deleted\n";
    return index==1899?0:1;
}
