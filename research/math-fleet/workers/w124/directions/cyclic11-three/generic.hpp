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
#include <unordered_map>
using Mask=unsigned;
using Col=std::array<int,10>;
using Profile=std::array<Col,6>;
using Block=std::array<int,6>;
using Placed=std::vector<std::array<Mask,10>>;
using Offsets=std::array<int,4>;
using Trans=std::array<std::array<int,6>,3>;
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
    int i,j,ni,nj;
    std::vector<int> rows;
    std::vector<std::array<Mask,4>> patterns;
    std::array<std::vector<unsigned char>,2048> adjacency;
    void init(int a,int b,const Profile& p,const std::array<Placed,6>& shapes){
        i=a;j=b;ni=shapes[i].size();nj=shapes[j].size();patterns.resize(ni*nj);
        for(int r=0;r<10;r++)if(p[i][r]&&p[j][r])rows.push_back(r);
        if(rows.size()>4)throw std::logic_error("unexpected incidence");
        for(int x=0;x<ni;x++)for(int y=0;y<nj;y++){
            for(int n=0;n<(int)rows.size();n++){
                int r=rows[n];
                Mask m=diff(shapes[j][y][r],shapes[i][x][r]);
                patterns[x*nj+y][n]=__builtin_popcount(m)==p[i][r]*p[j][r]?m:0;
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
    void prepare(Mask target){
        auto& data=adjacency[target];
        if(!data.empty())return;
        data.assign(ni*nj,0);
        for(int a=0;a<ni;a++)for(int b=0;b<nj;b++){
            Offsets v{};data[a*nj+b]=offsets(patterns[a*nj+b],0,target,v,nullptr);
        }
    }
    bool allowed(Mask goal,int a,int b)const{return adjacency[goal][a*nj+b]!=0;}
};
struct Constraints{
    std::array<std::array<int,6>,10> parent{},potential{};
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
struct Witnesses {
    std::vector<Offsets> choices;
    std::array<Mask,4> positive{},negative{};
};
struct Lift {
    Profile profile;
    std::array<Placed,6> shapes{};
    std::array<Incidence,15> pairs{};
    std::array<std::array<int,6>,6> index{};
    std::array<Mask,15> goal{};
    std::array<int,6> selected{};
    std::array<const Witnesses*,15> options{};
    std::unordered_map<std::uint64_t,Witnesses> cached;
    std::array<std::vector<int>,10> active;
    std::array<std::array<int,15>,10> position{};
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
            if(*std::max_element(data[i].begin(),data[i].end())==2){
                std::array<int,5> ds{1,2,3,4,5};shapes[i].resize(120);
                do{
                    int k=0;
                    for(int r=0;r<10;r++)shapes[i][id][r]=data[i][r]==2?1|bit(ds[k++]):data[i][r];
                    if(k!=5)throw std::logic_error("pair shape");
                    ++id;
                }while(std::next_permutation(ds.begin(),ds.end()));
                continue;
            }
            shapes[i].resize(20);
            for(auto tri:triangles){
                Mask occupied=bit(dist(tri[0],tri[1]))|bit(dist(tri[0],tri[2]))|bit(dist(tri[1],tri[2]));
                std::vector<int> remaining;
                for(int d=1;d<=5;d++)if(!(occupied&bit(d)))remaining.push_back(d);
                do{
                    int z=0;
                    for(int r=0;r<10;r++){
                        int m=data[i][r];
                        shapes[i][id][r]=m==0?0:m==1?1:m==2?1|bit(remaining[z++]):bit(tri[0])|bit(tri[1])|bit(tri[2]);
                    }
                    if(z!=2)throw std::logic_error("wrong column shape");
                    ++id;
                }while(std::next_permutation(remaining.begin(),remaining.end()));
            }
        }
        for(int r=0;r<10;r++)for(int i=0;i<6;i++)if(profile[i][r])active[r].push_back(i);
        int n=0;
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
            index[i][j]=index[j][i]=n;pairs[n].init(i,j,data,shapes);
            for(int k=0;k<(int)pairs[n].rows.size();k++)position[pairs[n].rows[k]][n]=k;
            ++n;
        }
    }
    void write(const Constraints& C){
        std::vector<Block> bases;
        for(auto t:trans){Block b{};for(int i=0;i<6;i++)b[i]=11*i+t[i];bases.push_back(b);}
        for(int r=0;r<10;r++){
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
    bool possible(const Constraints& current,const Incidence& pair,const Offsets& choice)const{
        for(int k=0;k<(int)pair.rows.size();k++){
            int r=pair.rows[k];
            auto a=current.root(r,pair.i),b=current.root(r,pair.j);
            if(a.first==b.first&&mod(b.second-a.second)!=choice[k])return false;
        }
        return true;
    }
    void offsets(Mask missing,const Constraints& previous){
        ++offset_nodes;
        if(!missing){write(previous);return;}
        int best=-1;std::size_t least=std::size_t(-1);
        for(Mask rem=missing;rem;rem&=rem-1){
            int q=__builtin_ctz(rem);std::size_t available=0;
            for(const auto& option:options[q]->choices){
                if(possible(previous,pairs[q],option)&&++available>=least)break;
            }
            if(!available)return;
            if(available<least){least=available;best=q;}
        }
        auto& pair=pairs[best];
        for(const auto& option:options[best]->choices){
            if(!possible(previous,pair,option))continue;
            Constraints next=previous;
            for(int k=0;k<(int)pair.rows.size();k++){
                if(!next.add(pair.rows[k],pair.i,pair.j,option[k]))throw std::logic_error("inconsistent branch");
            }
            offsets(missing^bit(best),next);
        }
    }
    bool row_possible(int row,int depth,std::array<int,6>& values)const{
        const auto& v=active[row];
        if(depth==(int)v.size())return true;
        int x=v[depth];Mask choices=full;
        for(int k=0;k<depth;k++){
            int y=v[k],q=index[x][y],slot=position[row][q];
            Mask permitted=x>y?options[q]->positive[slot]:options[q]->negative[slot];
            choices&=shift(permitted,values[y]);
        }
        for(Mask c=choices;c;c&=c-1){
            values[x]=__builtin_ctz(c);
            if(row_possible(row,depth+1,values))return true;
        }
        return false;
    }
    void refresh(int q){
            auto& p=pairs[q];
            const auto& pats=p.patterns[selected[p.i]*p.nj+selected[p.j]];
            std::uint64_t key=goal[q];
            for(Mask pat:pats)key=(key<<11)|pat;
            auto [it,added]=cached.try_emplace(key);
            auto& witness=it->second;
            if(added){
                Offsets v{};
                p.offsets(pats,0,goal[q],v,&witness.choices);
                for(auto& c:witness.choices)for(int k=0;k<(int)p.rows.size();k++){
                    witness.positive[k]|=bit(c[k]);witness.negative[k]|=bit(mod(-c[k]));
                }
            }
            options[q]=&witness;
    }
    bool partial_row(int r,const std::array<int,6>& members,int n,int depth,std::array<int,6>& values)const{
        if(depth==n)return true;
        if(depth<0||depth>=6||n>6)throw std::logic_error("partial row size");
        const int x=members[depth];Mask allow=full;
        for(int k=0;k<depth;k++){
            const int y=members[k],q=index[x][y],slot=position[r][q];
            const Mask m=x>y?options[q]->positive[slot]:options[q]->negative[slot];
            allow&=shift(m,values[y]);
        }
        for(Mask m=allow;m;m&=m-1){
            values[x]=__builtin_ctz(m);
            if(partial_row(r,members,n,depth+1,values))return true;
        }
        return false;
    }
    bool partial(Mask known){
        for(int q=0;q<15;q++)if((known&bit(pairs[q].i))&&(known&bit(pairs[q].j)))refresh(q);
        std::array<int,6> members{},values{};
        for(int r=0;r<10;r++){
            int n=0;for(int i:active[r])if(known&bit(i))members[n++]=i;
            if(n<3)continue;
            values[members[0]]=0;
            if(!partial_row(r,members,n,1,values))return false;
        }
        return true;
    }
    void finish(){
        ++shape_cliques;
        if(shape_cliques%1000000==0)std::cerr<<shape_cliques<<" shape cliques, "<<offset_nodes<<" offset nodes"<<std::endl;
        for(int q=0;q<15;q++)refresh(q);
        std::array<int,6> values{};
        for(int r=0;r<10;r++){
            values[active[r][0]]=0;
            if(!row_possible(r,1,values))return;
        }
        offsets((1u<<15)-1,Constraints{});
    }
};
