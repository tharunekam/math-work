#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using Key=std::array<int,8>;
struct Graph {
    std::array<int,18> degree{};
    std::array<std::array<int,18>,18> codegree{};
    explicit Graph(const std::string& word) {
        int t=0,edges=0;for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++){
            if(word.at(t++)!='1')continue; ++edges;
            for(auto x:{i,j,k})++degree[x];
            ++codegree[i][j];++codegree[i][k];++codegree[j][k];
        }
        if(edges!=485 || t!=int(word.size()))throw std::runtime_error("wrong skeleton");
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    std::ifstream file(argv[1]);std::string word;
    std::vector<Graph> graph;while(std::getline(file,word))graph.emplace_back(word);
    if(graph.size()!=823)return 3;
    std::map<Key,long long> forms;
    int id,count=0;while(std::cin>>id){
        std::array<unsigned,18> rows{};std::array<int,18> in{};
        int arcs=0;for(auto& r:rows){if(!(std::cin>>r)||r>=(1u<<18))return 4;
            arcs+=std::popcount(r);for(auto s=r;s;s&=s-1)++in[std::countr_zero(s)];}
        if(arcs!=108)return 5;const auto& g=graph.at(id);
        for(int i=0;i<18;i++)for(int j=i+1;j<18;j++){
            int direction=int(rows[i]>>j&1)-int(rows[j]>>i&1);
            Key a={g.degree[i],g.degree[j],g.codegree[i][j],std::popcount(rows[i]),std::popcount(rows[j]),in[i],in[j],direction};
            Key b={a[1],a[0],a[2],a[4],a[3],a[6],a[5],-direction};
            ++forms[std::min(a,b)];
        }++count;
    }
    if(count!=32891)return 6;
    std::cout<<"D1 D2 codegree out1 out2 in1 in2 direction count\n";
    for(auto [key,n]:forms){for(int v:key)std::cout<<v<<' ';std::cout<<n<<'\n';}
    std::cerr<<"assignments "<<count<<" forms "<<forms.size()<<" marked_pairs "<<count*153LL<<"\n";
}
