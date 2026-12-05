#pragma once
// Complete the eight sparse rows for five given transversal rows in Z/11.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=unsigned;
using Block=std::array<int,6>;
constexpr Mask full=(1u<<11)-1, sizes=(1u<<6)-2;
constexpr std::array<int,6> edge{3,2,5,4,1,0};
constexpr std::array<int,6> pred{5,4,1,0,3,2};
constexpr int mod(int t){return (t+22)%11;}
constexpr Mask bit(int x){return 1u<<x;}
int dist(int x,int y){return std::min(mod(x-y),mod(y-x));}
Mask shift(Mask a,int t){return ((a<<t)|(a>>(11-t)))&full;}
Mask subtract(Mask a,Mask b){
    Mask v=0;
    for(int x=0;x<11;x++)if(a&bit(x))for(int y=0;y<11;y++)if(b&bit(y))v|=bit(mod(x-y));
    return v;
}
struct Atom{Mask triple,pair,internal;int size;};
struct Solve{
    std::array<std::vector<Atom>,2048> atlas;
    std::array<std::array<std::array<Mask,2048>,6>,6> final_choices{};
    std::array<std::array<unsigned char,6>,5> table{};
    std::array<std::array<Mask,6>,6> goal{},required_offsets{};
    std::array<int,6> perm{0,1,2,3,4,5},z{},extra{};
    std::array<Atom,6> selected{};
    std::array<std::array<int,3>,2> closing{};
    std::uint64_t tables=0,permutations=0,unary_viable=0,within=0,partners=0,success=0;
    std::string prefix;
    explicit Solve(std::string output):prefix(std::move(output)){
        for(int i=0;i<6;i++)if(pred[edge[i]]!=i)throw std::logic_error("inverse edge map");
        for(int a=0;a<11;a++)for(int b=a+1;b<11;b++)for(int c=b+1;c<11;c++){
            const Mask inner=bit(dist(a,b))|bit(dist(a,c))|bit(dist(b,c));
            if(__builtin_popcount(inner)!=3)continue;
            const Mask X=bit(a)|bit(b)|bit(c);
            for(int d=1;d<=5;d++){
                const Mask Y=1|bit(d),covered=subtract(Y,X);
                if(__builtin_popcount(covered)==6)atlas[covered].push_back({X,Y,inner,d});
            }
        }
        for(int a=1;a<=5;a++)for(int b=1;b<=5;b++)for(int t=0;t<11;t++){
            const Mask u=subtract(shift(1|bit(b),t),1|bit(a));
            if(__builtin_popcount(u)==4)final_choices[a][b][u]|=bit(t);
        }
    }
    void save(){
        std::vector<Block> bases;
        for(const auto& row:table){
            Block base;
            for(int i=0;i<6;i++)base[i]=11*i+row[perm[i]];
            bases.push_back(base);
        }
        for(int i=0;i<6;i++){
            Block base;int n=0;
            for(int t=0;t<11;t++)if(selected[i].triple&bit(t))base[n++]=11*i+t;
            for(int t=0;t<11;t++)if(selected[i].pair&bit(t))base[n++]=11*edge[i]+t;
            base[n++]=11*(i^1)+z[i];if(n!=6)throw std::logic_error("bad row");
            bases.push_back(base);
        }
        for(int i=0;i<2;i++){
            Block base;
            for(int j=0;j<3;j++){
                const int k=2*j+i,c=closing[i][j];
                base[2*j]=11*k+c;base[2*j+1]=11*k+mod(c+extra[k]);
            }
            bases.push_back(base);
        }
        std::set<Block> design;
        for(auto base:bases)for(int t=0;t<11;t++){
            Block row=base;
            for(int& x:row)x=11*(x/11)+mod(x%11+t);
            std::sort(row.begin(),row.end());design.insert(row);
        }
        if(design.size()!=143)throw std::logic_error("wrong cardinality");
        std::array<std::array<int,66>,66> incidence{};
        for(const auto& r:design)for(int i=0;i<6;i++)for(int j=0;j<i;j++)++incidence[r[j]][r[i]];
        for(int i=0;i<66;i++)for(int j=i+1;j<66;j++)if(incidence[i][j]!=1)throw std::logic_error("invalid design");
        ++success;
        if(success<=50){
            std::ofstream out(prefix+std::to_string(success)+".txt");if(!out)throw std::runtime_error("output file");
            for(auto r:design)for(int j=0;j<6;j++)out<<r[j]+1<<(j<5?' ':'\n');
        }
    }
    void close(int t){
        if(t==2){save();return;}
        const int a=t,b=t+2,c=t+4;
        for(int x=0;x<11;x++)if(required_offsets[a][b]&bit(x)){
            for(int y=0;y<11;y++)if((required_offsets[a][c]&bit(y))&&(required_offsets[b][c]&bit(mod(y-x)))){
                closing[t]={0,x,y};close(t+1);
            }
        }
    }
    void singles(int i){
        if(i==6){
            ++partners;
            for(int r=0;r<6;r++){
                const int a=r^1,b=edge[r];
                const Mask partial=subtract(selected[r].pair,bit(z[r]));
                if((partial&goal[a][b])!=partial)return;
                const Mask options=final_choices[extra[a]][extra[b]][goal[a][b]^partial];
                if(!options)return;
                required_offsets[a][b]=options;Mask reverse=0;
                for(int t=0;t<11;t++)if(options&bit(t))reverse|=bit(mod(-t));
                required_offsets[b][a]=reverse;
            }
            close(0);return;
        }
        for(int a=0;a<11;a++){
            const Mask u=subtract(bit(a),selected[i].triple);
            if((u&goal[i][i+1])!=u)continue;
            for(int b=0;b<11;b++){
                if((u|subtract(selected[i+1].triple,bit(b)))!=goal[i][i+1])continue;
                z[i]=a;z[i+1]=b;singles(i+2);
            }
        }
    }
    void choose(int i){
        if(i==6){
            for(int k=0;k<6;k++){
                Mask missing=sizes^(selected[k].internal|bit(selected[pred[k]].size));
                if(__builtin_popcount(missing)!=1)return;
                extra[k]=__builtin_ctz(missing);
            }
            ++within;singles(0);return;
        }
        for(const auto& atom:atlas[goal[i][edge[i]]]){
            if(pred[i]<i&&(atom.internal&bit(selected[pred[i]].size)))continue;
            if(edge[i]<i&&(selected[edge[i]].internal&bit(atom.size)))continue;
            selected[i]=atom;choose(i+1);
        }
    }
    void run(){
        while(std::cin.read(reinterpret_cast<char*>(table.data()),30)){
            ++tables;
            std::array<std::array<Mask,6>,6> raw{};
            for(int i=0;i<6;i++)for(int j=0;j<6;j++){
                Mask present=0;for(const auto& row:table)present|=bit(mod(row[j]-row[i]));
                if(i!=j&&__builtin_popcount(present)!=5)throw std::logic_error("invalid transversal table");
                raw[i][j]=full^present;
            }
            do{
                ++permutations;bool ok=true;
                for(int i=0;i<6;i++){
                    if(atlas[raw[perm[i]][perm[edge[i]]]].empty()){ok=false;break;}
                }
                if(!ok)continue;
                ++unary_viable;
                for(int i=0;i<6;i++)for(int j=0;j<6;j++)goal[i][j]=raw[perm[i]][perm[j]];
                choose(0);
            }while(std::next_permutation(perm.begin()+1,perm.end()));
        }
        if(std::cin.gcount())throw std::runtime_error("truncated input");
        std::cout<<"{\"table_sets\":"<<tables<<",\"column_orders\":"<<permutations<<",\"viable_atom_shapes\":"
                 <<unary_viable<<",\"within_compatible\":"<<within<<",\"matched_singles\":"<<partners
                 <<",\"verified_designs\":"<<success<<"}\n";
    }
};
