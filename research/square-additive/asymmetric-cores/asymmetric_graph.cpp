// Enumerate square extensions of two distinct row anchors and two distinct column anchors.
#include "asymmetric_graph.hpp"

struct Core {
    int a,b,c,d;
    u64 row_gap() const {return u64(c)*c-u64(a)*a;}
    u64 first_col() const {return u64(a)*a;}
    u64 last_col() const {return u64(b)*b;}
};

struct Graph {
    std::vector<Label> rows, cols;
    std::vector<std::vector<int>> row_edges, col_edges;
    u64 survived=0, edges=0;
};

Graph make_graph(const Core& core,int qmax){
    Graph g;
    g.rows=vertices(core.first_col(),core.last_col(),0,core.row_gap(),qmax);
    g.cols=vertices(0,core.row_gap(),core.first_col(),core.last_col(),qmax);
    g.row_edges.resize(g.rows.size());g.col_edges.resize(g.cols.size());
    std::array<int,10> primes={241,251,257,263,269,271,277,281,283,293};
    std::vector<PrimeFilter> filters;
    std::vector<std::vector<int>> inverse;
    for(int p:primes){
        filters.emplace_back(p,g.cols);
        std::vector<int> inv(p,0); inv[1]=1;
        for(int j=2;j<p;++j)inv[j]=p-(p/j)*inv[p%j]%p;
        inverse.push_back(std::move(inv));
    }
    for(std::size_t i=0;i<g.rows.size();++i){
        const Label r=g.rows[i];
        std::array<const u64*,10> bits;
        for(std::size_t k=0;k<filters.size();++k){
            const auto& f=filters[k];const int p=f.p,mod=r.q%p;
            int rem=int(r.top%p);if(rem<0)rem+=p;
            const int arg=mod?(rem*inverse[k][mod]%p)*inverse[k][mod]%p:p;
            bits[k]=f.bits.data()+arg*f.words;
        }
        for(int w=0;w<filters[0].words;++w){
            u64 cand=bits[0][w]&bits[1][w]&bits[2][w]&bits[3][w]&bits[4][w];
            cand &= bits[5][w]&bits[6][w]&bits[7][w]&bits[8][w]&bits[9][w];
            while(cand){
                int j=w*64+__builtin_ctzll(cand);cand&=cand-1;++g.survived;
                const Label c=g.cols[j];
                if(!square(r.top*c.q*c.q+c.top*r.q*r.q))continue;
                g.row_edges[i].push_back(j);g.col_edges[j].push_back(int(i));++g.edges;
            }
        }
    }
    return g;
}

void print_label(Label v){std::cout<<" "<<decimal(v.top)<<"/"<<v.q*v.q;}

bool rectangles(const Core& core,const Graph& g,bool reverse,int old_denominator,u64& count,u64& old_integral){
    const auto& rows=reverse?g.cols:g.rows;
    const auto& cols=reverse?g.rows:g.cols;
    const auto& adjacency=reverse?g.col_edges:g.row_edges;
    std::map<std::pair<int,int>,std::vector<int>> pairs;
    for(std::size_t i=0;i<adjacency.size();++i){
        const auto& ns=adjacency[i];
        for(std::size_t j=0;j<ns.size();++j)for(std::size_t k=j+1;k<ns.size();++k)
            pairs[{ns[j],ns[k]}].push_back(int(i));
    }
    for(const auto& [cc,rr]:pairs){
        for(std::size_t i=0;i<rr.size();++i)for(std::size_t j=i+1;j<rr.size();++j)
            for(std::size_t k=j+1;k<rr.size();++k){
                const int a=rr[i],b=rr[j],c=rr[k];
                const bool mixed=rows[a].q>1||rows[b].q>1||rows[c].q>1
                                 ||cols[cc.first].q>1||cols[cc.second].q>1;
                if(!mixed){++old_integral;continue;}
                if(std::max({rows[a].q,rows[b].q,rows[c].q,cols[cc.first].q,cols[cc.second].q})<=old_denominator)continue;
                const auto& ba=adjacency[a];const auto& bb=adjacency[b];const auto& bc=adjacency[c];
                int third=-1;
                for(int z:ba)if(z!=cc.first && z!=cc.second
                    && std::binary_search(bb.begin(),bb.end(),z) && std::binary_search(bc.begin(),bc.end(),z)){
                    third=z;break;
                }
                const char* type=third<0?"rectangle":"witness";
                std::cout<<type<<" "<<core.a<<" "<<core.b<<" "<<core.c<<" "<<core.d<<" "<<reverse;
                print_label(rows[a]);print_label(rows[b]);print_label(rows[c]);
                print_label(cols[cc.first]);print_label(cols[cc.second]);
                if(third>=0){print_label(cols[third]);std::cout<<std::endl;return true;}
                std::cout<<"\n";++count;
            }
    }
    return false;
}

int main(int argc,char**argv){
    if(argc!=2 && argc!=3)return 2;
    int qmax=std::stoi(argv[1]);if(qmax<1||qmax>3000)return 3;
    const int previous=argc==3?std::stoi(argv[2]):0;
    if(previous<0||previous>=qmax)return 3;
    Core c;
    while(std::cin>>c.a>>c.b>>c.c>>c.d){
        if(c.a<1 || !(c.a<c.b && c.b<c.c && c.c<c.d) || c.d>2000
            || c.a*c.a+c.d*c.d!=c.b*c.b+c.c*c.c || std::gcd(std::gcd(c.a,c.b),std::gcd(c.c,c.d))!=1)return 4;
        Graph g=make_graph(c,qmax);
        u64 n=0,old=0;
        if(rectangles(c,g,false,previous,n,old)||rectangles(c,g,true,previous,n,old))return 0;
        std::cout<<"core "<<c.a<<" "<<c.b<<" "<<c.c<<" "<<c.d<<" "<<g.rows.size()<<" "<<g.cols.size()
                 <<" "<<g.survived<<" "<<g.edges<<" "<<n<<" "<<old<<std::endl;
    }
}
