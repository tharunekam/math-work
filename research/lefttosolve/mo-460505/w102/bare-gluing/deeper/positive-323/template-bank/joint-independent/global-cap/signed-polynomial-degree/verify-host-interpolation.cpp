// c++ -std=c++17 -O2 verify-host-interpolation.cpp -o /tmp/host-poly
// /tmp/host-poly native-support-19.tsv > /tmp/host-poly-cpp.bin
// Output is a concatenation of five little-endian uint16 values per counterexample.
#define W102_FIELD_REUSE
#include "verify-field-presentations.cpp"
#include <fstream>
#include <sstream>

using Table=std::vector<std::pair<int,int>>;
struct Model {int id; Table table;};

class FastField {
    std::array<int,order> log{};
    std::array<int,2*period> exp{};
    std::vector<int> addition;
public:
    std::array<int,order> minus{},smaller{},square{};
    explicit FastField(const Field& field,const std::vector<int>& sum) : addition(sum) {
        minus[0]=0;
        for(int a=1;a<order;++a)minus[a]=addition[order*a+a];
        for(int a=0;a<order;++a)smaller[a]=std::min(a,minus[a]);
        int x=1;
        const bool negative = field.modulus[0]==2;
        log.fill(-1);
        for(int i=0;i<period;++i){
            if(log[x]!=-1)throw std::runtime_error("primitive field cycle");
            log[x]=i;exp[i]=exp[period+i]=x;
            x=field.theta[x];if(negative)x=minus[x];
        }
        if(x!=1)throw std::runtime_error("cycle endpoint");
        for(int a=0;a<order;++a)square[a]=mult(a,a);
    }
    int add(int a,int b) const{return addition[order*a+b];}
    int sub(int a,int b) const{return add(a,minus[b]);}
    int mult(int a,int b) const{return a&&b?exp[log[a]+log[b]]:0;}
    int div(int a,int b) const{
        if(!b)throw std::runtime_error("repeated interpolation node");
        return a?exp[period+log[a]-log[b]]:0;
    }
    std::vector<int> weights(const Table& nodes) const {
        std::vector<int> w;
        for(auto [x,y]:nodes){
            int den=1;
            for(auto [z,unused]:nodes)if(z!=x)den=mult(den,sub(x,z));
            w.push_back(div(y,den));
        }
        return w;
    }
    std::pair<int,int> interpolate(const Table& nodes,const std::vector<int>& w,int at) const {
        int vanishing=1,sum=0;
        for(std::size_t j=0;j<nodes.size();++j){
            const auto [x,y]=nodes[j];
            if(x==at)return {y,0};
            const int dx=sub(at,x);vanishing=mult(vanishing,dx);
            sum=add(sum,div(w[j],dx));
        }
        return {mult(vanishing,sum),vanishing};
    }
};

void emit(int k){std::cout.put(k&255);std::cout.put(k>>8);}

#ifndef W102_HOST_REUSE
int main(int argc,char** argv){
    if(argc!=2)throw std::runtime_error("expected the support-19 TSV filename");
    for(int n=0;n<order;++n){
        int r=n;for(int j=0;j<7;++j){digits[n][j]=r%3;r/=3;}
    }
    std::ifstream input(argv[1]);
    if(!input)throw std::runtime_error("could not open input");
    std::vector<Model> hosts;
    for(std::string line;std::getline(input,line);){
        std::istringstream row(line);Model m;
        if(!(row>>m.id))throw std::runtime_error("invalid row ID");
        for(int i=0;i<13;++i){int x,t;if(!(row>>x>>t))throw std::runtime_error("short signed row");m.table.emplace_back(x,t);}
        std::string rest;if(row>>rest)throw std::runtime_error("extra signed data");
        hosts.push_back(m);
    }
    if(hosts.size()!=515)throw std::runtime_error("wrong native roster");
    const auto original=originalData();
    std::vector<int> addition(order*order);
    for(int a=0;a<order;++a)for(int b=0;b<order;++b)
        addition[a*order+b]=(a+b)%3+3*addition[(a/3)*order+b/3];
    int fields=0;
    for(int p=1;p<order;++p)if(irreducible(p)){
        ++fields;Field slow(p);FastField f(slow,addition);
        Table anchors{{0,0}};
        for(auto [x,t]:original)anchors.emplace_back(f.square[x],t);
        const auto weights=f.weights(anchors);
        std::array<int,order> base{},vanishing{};
        for(int x=0;x<order;++x)if(x==f.smaller[x]){
            auto [a,b]=f.interpolate(anchors,weights,f.square[x]);
            base[x]=base[f.minus[x]]=a;vanishing[x]=vanishing[f.minus[x]]=b;
        }
        for(const auto& m:hosts){
            Table nodes;
            for(auto [x,t]:m.table)if(!original.count(x))
                nodes.emplace_back(f.square[x],f.div(f.sub(t,base[x]),vanishing[x]));
            if(nodes.size()!=10)throw std::runtime_error("wrong number of added axes");
            const auto w=f.weights(nodes);
            auto value=[&](int x){return f.add(base[x],f.mult(vanishing[x],f.interpolate(nodes,w,f.square[x]).first));};
            for(auto [x,t]:m.table)if(value(x)!=t)throw std::runtime_error("signed native mismatch");
            bool failed=false;
            for(int x=1;x<order&&!failed;++x)if(x==f.smaller[x]&&!original.count(x)){
                int t=value(x);if(!t)continue;
                for(int y:{f.add(x,t),f.sub(x,t)}){
                    int u=value(y);if(u==t)continue;
                    for(int entry:{m.id,x,t,y,u})emit(entry);
                    failed=true;break;
                }
            }
            if(!failed)throw std::runtime_error("a candidate survived");
        }
    }
    if(fields!=312)throw std::runtime_error("wrong number of fields");
}
#endif
