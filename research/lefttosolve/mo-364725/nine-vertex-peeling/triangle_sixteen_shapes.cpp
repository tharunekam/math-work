// Classify singular triangular profiles of total excess sixteen on ten points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using Bits=unsigned __int128;
int first(Bits x){auto l=std::uint64_t(x);return l?std::countr_zero(l):64+std::countr_zero(std::uint64_t(x>>64));}
int count(Bits x){return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));}
struct Profiles{
    std::vector<int> triangles,tetrahedra;std::array<int,1024> id{},edge_id{};
    std::array<std::uint64_t,120> triangle_edges{};std::array<Bits,210> bd{};
    std::array<std::array<int,4>,210> tetra_rows{};
    std::array<std::array<std::array<std::uint64_t,4>,4>,210> face_intersections{};
    std::array<int,120> weights{};int residual[2]{};
    Bits C=0;std::array<std::uint64_t,6> counts{};
    void init(){
        int e=0;for(unsigned r=0;r<1024;++r)if(std::popcount(r)==2)edge_id[r]=e++;
        for(unsigned t=0;t<1024;++t)if(std::popcount(t)==3){
            int i=triangles.size();id[t]=i;triangles.push_back(t);
            for(unsigned b=t;b;b&=b-1)triangle_edges[i]|=std::uint64_t(1)<<edge_id[t^(b&-b)];}
        for(unsigned t=0;t<1024;++t)if(std::popcount(t)==4){
            int i=tetrahedra.size(),j=0;tetrahedra.push_back(t);
            for(unsigned b=t;b;b&=b-1){int r=id[t^(b&-b)];bd[i]|=Bits(1)<<r;tetra_rows[i][j++]=r;}
            for(int a=0;a<4;++a)for(int b=a+1;b<4;++b){int edge=triangles[tetra_rows[i][a]]&triangles[tetra_rows[i][b]];
                face_intersections[i][a][b]=std::uint64_t(1)<<edge_id[edge];}}
        for(int mask:{7,11,21,41,49,38,26,50,28,44})C|=Bits(1)<<id[mask];
    }
    void audit(Bits J,Bits O,Bits high){
        ++counts[0];std::array<std::uint64_t,45> pivots{};std::array<unsigned,45> tags{};
        std::vector<int> labels;std::vector<unsigned> kernel{0};unsigned odd=0;
        for(Bits m=J;m;m&=m-1){int t=first(m),i=labels.size();labels.push_back(t);
            if((O>>t)&1)odd|=1u<<i;
            std::uint64_t x=triangle_edges[t];unsigned z=1u<<i;
            while(x){int b=std::countr_zero(x);if(!pivots[b]){pivots[b]=x;tags[b]=z;break;}x^=pivots[b];z^=tags[b];}
            if(!x){int n=kernel.size();for(int j=0;j<n;++j)kernel.push_back(kernel[j]^z);}}
        unsigned small_support=0;
        for(unsigned w:kernel){int size=std::popcount(w),opposite=std::popcount(w^odd);
            if((size<10&&size>6)||(size<10&&opposite<10)){++counts[1];return;}
            if(size<10)small_support|=w;}
        Bits forbidden=high;
        for(unsigned b=small_support;b;b&=b-1)forbidden|=Bits(1)<<labels[std::countr_zero(b)];
        unsigned forbidden_local=0;for(int i=0;i<int(labels.size());++i)if((forbidden>>labels[i])&1)forbidden_local|=1u<<i;
        for(unsigned w:kernel)if(std::popcount(w)>=10 && !(w&~forbidden_local)){
            ++counts[2];degree_test();return;}
        std::uint64_t bad_edges=0;for(Bits b=forbidden;b;b&=b-1)bad_edges|=triangle_edges[first(b)];
        for(int i=0;i<210;++i){
            if(!(bd[i]&~J))continue; // its entire boundary would be filled by the orientable sheets
            int eligible=0;for(int j=0;j<4;++j)if(!((forbidden>>tetra_rows[i][j])&1))eligible|=1<<j;
            int reach=eligible&-eligible;
            for(int rep=0;rep<3;++rep)for(int a=0;a<4;++a)for(int b=a+1;b<4;++b)
                if((eligible>>a&1)&&(eligible>>b&1)&&!(face_intersections[i][a][b]&bad_edges)&&
                   ((reach>>a&1)||(reach>>b&1)))reach|=(1<<a)|(1<<b);
            if(reach!=eligible){++counts[3];degree_test();return;}
        }
        ++counts[4];
    }
    void degree_test(){
        std::array<int,10> local{};
        for(int i=0;i<120;++i)if(weights[i])for(int v=0;v<10;++v)if(triangles[i]>>v&1)local[v]+=weights[i];
        for(int f:{39,40}){
            int T=(4*f-16)/2,limit=T-f-10,total=0;
            for(int e:local){int d=(2*limit+e)/3;total+=d-((d-e)&1);}
            if(total>=4*f){
                ++residual[f-39];std::cout<<f;
                for(int i=0;i<120;++i)for(int copy=0;copy<weights[i];++copy)std::cout<<" "<<triangles[i];
                std::cout<<"\n";
            }
        }
    }
    void add(Bits J,Bits O,Bits high,int start,int left){
        if(!left){audit(J,O,high);return;}
        for(int j=start;j<120;++j){Bits bit=Bits(1)<<j;weights[j]+=2;add(J|bit,O,high|bit,j,left-1);weights[j]-=2;}
    }
    void family(Bits D){Bits O=C^D,J=C|D;for(int i=0;i<120;++i)weights[i]=(O>>i&1)?1:(J>>i&1)?2:0;add(J,O,J&~O,0,(6-count(D))/2);}
    void run(){
        init();family(0);for(Bits x:bd)family(x);
        for(int i=0;i<210;++i)for(int j=i+1;j<210;++j)if(count(bd[i]&bd[j])==1)family(bd[i]^bd[j]);
        std::cerr<<"pending39 "<<residual[0]<<" pending40 "<<residual[1]<<"\n";std::cerr<<"all incompatible forbidden_cycle disconnected proven\n";for(int i=0;i<5;++i)std::cerr<<counts[i]<<" ";std::cerr<<"\n";
    }
};
int main(){
    Profiles profiles;
    profiles.run();
    return (profiles.residual[0] || profiles.residual[1] || profiles.counts[0] != 322960) ? 1 : 0;
}
