// Reuse the exact bounded graph and emit every square 4x4 around its two-by-two anchor.
#define main asymmetric_graph_original_main
#include "asymmetric_graph.cpp"
#undef main

int main(int argc,char**argv){
    if(argc!=2)return 2;int q=std::stoi(argv[1]);if(q<1||q>3000)return 3;
    Core core;
    while(std::cin>>core.a>>core.b>>core.c>>core.d){
        if(!(0<core.a&&core.a<core.b&&core.b<core.c&&core.c<core.d)||core.d>2000||
           core.a*core.a+core.d*core.d!=core.b*core.b+core.c*core.c||
           std::gcd(std::gcd(core.a,core.b),std::gcd(core.c,core.d))!=1)return 4;
        auto g=make_graph(core,q);
        std::map<std::pair<int,int>,std::vector<int>> prior;u64 count=0;
        for(int i=0;i<int(g.rows.size());++i){
            auto& next=g.row_edges[i];
            for(int j=0;j<int(next.size());++j)for(int k=0;k<j;++k){
                int a=next[k],b=next[j];auto& previous=prior[{a,b}];
                for(int h:previous){
                    std::cout<<"grid "<<core.a<<' '<<core.b<<' '<<core.c<<' '<<core.d;
                    print_label(g.rows[h]);print_label(g.rows[i]);print_label(g.cols[a]);print_label(g.cols[b]);
                    std::cout<<'\n';++count;
                }
                previous.push_back(i);
            }
        }
        std::cout<<"base "<<core.a<<' '<<core.b<<' '<<core.c<<' '<<core.d<<' '<<g.rows.size()<<' '<<g.cols.size()<<' '<<g.edges<<' '<<count<<'\n';
    }
    return 0;
}
