#pragma once
// Place the sparse rows for four specified transversal C11 block orbits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=unsigned;
using Col=std::array<int,9>;
using Profile=std::array<Col,6>;
using Block=std::array<int,6>;
using Placed=std::array<std::array<Mask,9>,20>;
using Offsets=std::array<int,4>;
using Trans=std::array<std::array<int,6>,4>;
constexpr int field=11;
constexpr Mask full=(1u<<11)-1;
constexpr int mod(int x){return (x+33)%11;}
constexpr Mask bit(int x){return 1u<<x;}
Mask shift(Mask x,int t){return ((x<<t)|(x>>(11-t)))&full;}
Mask diff(Mask a,Mask b){
    Mask result=0;
    for(int i=0;i<11;i++)if(a&bit(i))for(int j=0;j<11;j++)if(b&bit(j))result|=bit(mod(i-j));
    return result;
}
int dist(int x,int y){return std::min(mod(x-y),mod(y-x));}
struct Incidence{
    int i,j;
    std::vector<int> rows;
    std::array<std::array<std::array<Mask,4>,20>,20> patterns{};
    std::array<std::vector<Mask>,2048> adjacency;
    void init(int a,int b,const Profile& p,const std::array<Placed,6>& shapes){
        i=a;j=b;
        for(int r=0;r<9;r++)if(p[i][r]&&p[j][r])rows.push_back(r);
        if(rows.size()>4)throw std::logic_error("unexpected incidence");
        for(int x=0;x<20;x++)for(int y=0;y<20;y++){
            for(int n=0;n<(int)rows.size();n++){
                int r=rows[n];
                Mask m=diff(shapes[j][y][r],shapes[i][x][r]);
                patterns[x][y][n]=__builtin_popcount(m)==p[i][r]*p[j][r]?m:0;
            }
        }
    }
    bool offsets(const std::array<Mask,4>& patterns,int k,Mask left,Offsets& chosen,
                 std::vector<Offsets>* out)const{
        if(k==(int)rows.size()){
            if(left)throw std::logic_error("pair cardinality");
            if(out)out->push_back(chosen);
            return true;
        }
        if(k<0||k>=4)throw std::logic_error("invalid pair incidence index");
        if(!patterns[k])return false;
        bool found=false;
        for(int t=0;t<11;t++){
            Mask m=shift(patterns[k],t);
            if((m&left)!=m)continue;
            chosen[k]=t;
            if(offsets(patterns,k+1,left^m,chosen,out)){
                if(!out)return true;
                found=true;
            }
        }
        return found;
    }
    Mask neighbors(Mask target,int x){
        auto& data=adjacency[target];
        if(data.empty()){
            data.assign(40,0);
            for(int a=0;a<20;a++)for(int b=0;b<20;b++){
                Offsets v{};
                if(offsets(patterns[a][b],0,target,v,nullptr)){
                    data[a]|=bit(b);data[20+b]|=bit(a);
                }
            }
        }
        return data[x];
    }
};
struct Constraints{
    std::array<std::array<int,6>,9> parent{},potential{};
    Constraints(){for(auto& row:parent)std::iota(row.begin(),row.end(),0);}
    std::pair<int,int> root(int r,int a)const{
        int t=0;
        while(parent[r][a]!=a){t+=potential[r][a];a=parent[r][a];}
        return {a,t%11};
    }
    bool add(int r,int a,int b,int offset){
        auto [u,i]=root(r,a);auto [v,j]=root(r,b);
        if(u==v)return mod(j-i)==offset;
        parent[r][v]=u;potential[r][v]=mod(offset+i-j);return true;
    }
};
struct Lift {
    Profile profile;
    std::array<Placed,6> shapes{};
    std::array<Incidence,15> pairs{};
    std::array<std::array<int,6>,6> index{};
    std::array<Mask,15> goal{};
    std::array<int,6> selected{};
    std::array<std::vector<Offsets>,15> options{};
    Trans trans{};
    std::string prefix;
    std::uint64_t tables=0,shape_cliques=0,offset_nodes=0,solutions=0;
    explicit Lift(const Profile& data,std::string out):profile(data),prefix(std::move(out)){
        std::set<std::array<int,3>> triangles;
        for(int a=1;a<11;a++)for(int b=a+1;b<11;b++){
            std::array<int,3> q{0,a,b};
            if(__builtin_popcount(bit(dist(0,a))|bit(dist(0,b))|bit(dist(a,b)))!=3)continue;
            auto rep=q;
            for(int x:q){
                std::array<int,3> other{mod(-x),mod(a-x),mod(b-x)};
                std::sort(other.begin(),other.end());rep=std::min(rep,other);
            }
            triangles.insert(rep);
        }
        if(triangles.size()!=10)throw std::logic_error("triple shapes");
        for(int i=0;i<6;i++){
            int id=0;
            for(auto tri:triangles){
                Mask occupied=bit(dist(tri[0],tri[1]))|bit(dist(tri[0],tri[2]))|bit(dist(tri[1],tri[2]));
                std::vector<int> remaining;
                for(int d=1;d<=5;d++)if(!(occupied&bit(d)))remaining.push_back(d);
                do{
                    int z=0;
                    for(int r=0;r<9;r++){
                        int m=data[i][r];
                        shapes[i][id][r]=m==0?0:m==1?1:m==2?1|bit(remaining[z++]):bit(tri[0])|bit(tri[1])|bit(tri[2]);
                    }
                    if(z!=2)throw std::logic_error("wrong column shape");
                    ++id;
                }while(std::next_permutation(remaining.begin(),remaining.end()));
            }
        }
        int n=0;
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
            index[i][j]=index[j][i]=n;pairs[n++].init(i,j,data,shapes);
        }
    }
    void write(const Constraints& C){
        std::vector<Block> bases;
        for(auto t:trans){Block b{};for(int i=0;i<6;i++)b[i]=11*i+t[i];bases.push_back(b);}
        for(int r=0;r<9;r++){
            Block b{};int n=0;
            for(int i=0;i<6;i++){
                auto [root,o]=C.root(r,i);(void)root;
                Mask m=shift(shapes[i][selected[i]][r],o);
                for(int x=0;x<11;x++)if(m&bit(x))b[n++]=11*i+x;
            }
            if(n!=6)throw std::logic_error("wrong sparse row weight");
            bases.push_back(b);
        }
        std::set<Block> design;
        for(auto b:bases)for(int t=0;t<11;t++){
            Block r=b;for(int& x:r)x=11*(x/11)+mod(x%11+t);
            std::sort(r.begin(),r.end());design.insert(r);
        }
        if(design.size()!=143)throw std::logic_error("wrong number of rows");
        std::array<std::array<int,66>,66> cnt{};
        for(auto r:design)for(int i=0;i<6;i++)for(int j=0;j<i;j++)++cnt[r[j]][r[i]];
        for(int i=0;i<66;i++)for(int j=i+1;j<66;j++)if(cnt[i][j]!=1)throw std::logic_error("bad coverage");
        ++solutions;
        if(solutions<=20){
            std::ofstream out(prefix+std::to_string(solutions)+".txt");if(!out)throw std::runtime_error("output file");
            for(auto r:design)for(int i=0;i<6;i++)out<<r[i]+1<<(i<5?' ':'\n');
        }
    }
    void offsets(const std::array<int,15>& order,int depth,const Constraints& previous){
        ++offset_nodes;
        if(depth==15){write(previous);return;}
        int pi=order[depth];auto& p=pairs[pi];
        for(const auto& choice:options[pi]){
            Constraints assignment=previous;bool ok=true;
            for(int k=0;k<(int)p.rows.size();k++){
                if(!assignment.add(p.rows[k],p.i,p.j,choice[k])){ok=false;break;}
            }
            if(ok)offsets(order,depth+1,assignment);
        }
    }
    void finish(){
        ++shape_cliques;
        std::array<int,15> order{};
        std::iota(order.begin(),order.end(),0);
        for(int pi=0;pi<15;pi++){
            auto& p=pairs[pi];
            options[pi].clear();Offsets x{};
            p.offsets(p.patterns[selected[p.i]][selected[p.j]],0,goal[pi],x,&options[pi]);
        }
        std::stable_sort(order.begin(),order.end(),[&](int x,int y){return options[x].size()<options[y].size();});
        offsets(order,0,Constraints{});
    }
    void choose(std::array<Mask,6> choices,Mask unknown){
        if(!unknown){finish();return;}
        int i=-1,best=21;
        for(int j=0;j<6;j++)if(unknown&bit(j)){
            int k=__builtin_popcount(choices[j]);
            if(!k)return;
            if(k<best){i=j;best=k;}
        }
        unknown^=bit(i);
        for(Mask curr=choices[i];curr;curr&=curr-1){
            int shape=__builtin_ctz(curr);selected[i]=shape;
            auto other=choices;bool ok=true;
            for(int j=0;j<6;j++)if(unknown&bit(j)){
                int pi=index[i][j];other[j]&=pairs[pi].neighbors(goal[pi],shape+(i>j?20:0));
                if(!other[j]){ok=false;break;}
            }
            if(ok)choose(other,unknown);
        }
    }
    void test(const Trans& t){
        trans=t;++tables;
        std::array<Mask,6> choices;choices.fill((1u<<20)-1);
        for(int pi=0;pi<15;pi++){
            auto& p=pairs[pi];Mask used=0;
            for(auto row:t)used|=bit(mod(row[p.j]-row[p.i]));
            if(__builtin_popcount(used)!=4)throw std::logic_error("invalid transversal rows");
            goal[pi]=full^used;
        }
        choose(choices,63);
    }
};
