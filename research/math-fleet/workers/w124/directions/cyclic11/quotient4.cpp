// All C11 incidence quotients with exactly four transversal rows.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using Column=std::array<int,9>;
using Matrix=std::array<Column,6>;
struct Search{
    Matrix matrix{};
    std::array<std::vector<Column>,6> options;
    std::set<Matrix> representatives;
    std::array<int,9> used{};
    std::array<std::uint64_t,7> visited{};
    Search(){
        for(int i=0;i<6;i++){
            Column base{0,0,0,0,0,1,1,2,2};
            do{
                if(base[i])continue;
                Column c=base;c[i]=3;options[i].push_back(c);
            }while(std::next_permutation(base.begin(),base.end()));
        }
    }
    Matrix permuted(const std::array<int,6>& a,const std::array<int,3>& b)const{
        Matrix r{};
        for(int i=0;i<6;i++){
            for(int j=0;j<6;j++)r[i][j]=matrix[a[i]][a[j]];
            for(int j=0;j<3;j++)r[i][6+j]=matrix[a[i]][6+b[j]];
        }
        return r;
    }
    bool canonical_prefix(int depth)const{
        std::array<int,6> a{0,1,2,3,4,5};
        // Keep the already-built column indices individually fixed. All
        // remaining labels and all three unmarked rows may be permuted.
        do{
            std::array<int,3> b{0,1,2};
            do{
                const auto other=permuted(a,b);
                if(std::lexicographical_compare(other.begin(),other.begin()+depth,matrix.begin(),matrix.begin()+depth))return false;
            }while(std::next_permutation(b.begin(),b.end()));
        }while(std::next_permutation(a.begin()+depth,a.end()));
        return true;
    }
    void solve(int i){
        ++visited[i];
        if(i==6){
            if(std::any_of(used.begin(),used.end(),[](int v){return v!=6;}))return;
            for(int j=6;j<9;j++){
                bool all=true;for(int k=0;k<6;k++)all&=matrix[k][j]==1;
                if(all)return;
            }
            std::array<int,6>a{0,1,2,3,4,5};Matrix least=matrix;
            do{
                std::array<int,3>b{0,1,2};
                do{least=std::min(least,permuted(a,b));}while(std::next_permutation(b.begin(),b.end()));
            }while(std::next_permutation(a.begin(),a.end()));
            representatives.insert(least);return;
        }
        for(const auto& c:options[i]){
            bool ok=true;
            for(int j=0;j<i;j++)if(std::inner_product(c.begin(),c.end(),matrix[j].begin(),0)!=7)ok=false;
            if(!ok)continue;
            for(int j=0;j<9;j++){
                if(used[j]+c[j]+((j>i&&j<6)?3:0)>6)ok=false;
            }
            if(!ok)continue;
            matrix[i]=c;
            if(!canonical_prefix(i+1))continue;
            for(int j=0;j<9;j++)used[j]+=c[j];
            solve(i+1);
            for(int j=0;j<9;j++)used[j]-=c[j];
        }
    }
};
int main(){
    Search s;s.solve(0);
    for(const auto& m:s.representatives){
        std::cout<<"{\"columns\":[";
        for(int i=0;i<6;i++){
            if(i)std::cout<<",";
            std::cout<<"[";
            for(int j=0;j<9;j++)std::cout<<(j?",":"")<<m[i][j];
            std::cout<<"]";
        }
        std::cout<<"]}\n";
    }
    std::cerr<<"{\"quotient_classes\":"<<s.representatives.size()<<",\"visited\":[";
    for(int i=0;i<=6;i++)std::cerr<<(i?",":"")<<s.visited[i];
    std::cerr<<"]}\n";
}
