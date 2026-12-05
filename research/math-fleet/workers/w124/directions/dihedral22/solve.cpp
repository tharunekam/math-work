// Exact cover of all nonadjacent graph-edge pairs by dihedral block orbits.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Link {int up,down,left,right,col,row;};
class Cover {
    std::vector<Link> table;
    std::vector<int> cardinality,path,answer;
    std::uint64_t nodes=0,limit;
    bool cutoff=false;
    void cover(int col){
        table[table[col].right].left=table[col].left;
        table[table[col].left].right=table[col].right;
        for(int p=table[col].down;p!=col;p=table[p].down){
            for(int q=table[p].right;q!=p;q=table[q].right){
                table[table[q].down].up=table[q].up;
                table[table[q].up].down=table[q].down;
                --cardinality[table[q].col];
            }
        }
    }
    void uncover(int col){
        for(int p=table[col].up;p!=col;p=table[p].up){
            for(int q=table[p].left;q!=p;q=table[q].left){
                ++cardinality[table[q].col];
                table[table[q].down].up=q;table[table[q].up].down=q;
            }
        }
        table[table[col].right].left=col;table[table[col].left].right=col;
    }
    bool dfs(){
        if(nodes==limit){cutoff=true;return true;}
        ++nodes;
        if(table[0].right==0){answer=path;return true;}
        int col=table[0].right;
        for(int j=table[col].right;j;j=table[j].right){
            if(cardinality[j]<cardinality[col])col=j;
        }
        if(!cardinality[col])return false;
        cover(col);
        for(int i=table[col].down;i!=col;i=table[i].down){
            path.push_back(table[i].row);
            for(int j=table[i].right;j!=i;j=table[j].right)cover(table[j].col);
            bool done=dfs();
            for(int j=table[i].left;j!=i;j=table[j].left)uncover(table[j].col);
            path.pop_back();
            if(done){uncover(col);return true;}
        }
        uncover(col);return false;
    }
public:
    Cover(int m,std::uint64_t max_nodes):cardinality(m+1,0),limit(max_nodes) {
        for(int j=0;j<=m;j++)table.push_back({j,j,(j+m)%(m+1),(j+1)%(m+1),j,-1});
    }
    void add(const std::vector<int>& row,int id){
        const int k=static_cast<int>(row.size()),start=static_cast<int>(table.size());
        for(int j=0;j<k;j++){
            const int idx=start+j,col=row[j]+1;
            if(col<=0||col>=static_cast<int>(cardinality.size()))throw std::runtime_error("bad column");
            table.push_back({table[col].up,col,start+(j+k-1)%k,start+(j+1)%k,col,id});
            table[table[col].up].down=idx;table[col].up=idx;++cardinality[col];
        }
    }
    void solve(const std::string& id){
        dfs();
        std::cout<<"{\"instance\":\""<<id<<"\",\"nodes\":"<<nodes<<",\"status\":\""
                 <<(cutoff?"incomplete":answer.empty()?"infeasible":"solution")<<"\",\"rows\":[";
        for(std::size_t j=0;j<answer.size();j++)std::cout<<(j?",":"")<<answer[j];
        std::cout<<"]}"<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc!=3)return 2;
    int m,k;if(!(std::cin>>m>>k))return 3;
    Cover problem(m,std::stoull(argv[2]));
    for(int i=0;i<k;i++){
        int w;if(!(std::cin>>w)||w<1)return 3;
        std::vector<int> row(w);
        for(int& c:row)if(!(std::cin>>c))return 3;
        problem.add(row,i);
    }
    problem.solve(argv[1]);
}
