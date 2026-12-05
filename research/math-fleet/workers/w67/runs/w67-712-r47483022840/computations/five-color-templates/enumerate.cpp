// Enumerate labelled five-color tetrahedron-free templates and certify sorted weights.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

constexpr int n = 5;
using Coeff = __int128_t;
using Tensor = std::array<Coeff, n*n*n>;
constexpr int ix(int i,int j,int k) { return (n*i+j)*n+k; }
constexpr int pop(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int word[n][n][n];
int ordinary[10];
struct Pair {int a,b;};
struct Triple {int a,b,c;};
std::vector<Pair> pairs;
std::vector<Triple> triples;
std::vector<int> quads;

void prepare() {
    int bits=0;
    for(int a=0;a<n;a++) for(int b=a;b<n;b++) for(int c=b;c<n;c++) {
        if(a==c)continue;
        std::array<int,3> order{a,b,c};
        do { word[order[0]][order[1]][order[2]]=1<<bits; }
        while(std::next_permutation(order.begin(),order.end()));
        bits++;
    }
    if(bits!=30)std::abort();
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
        pairs.push_back({i,j});
        for(int k=j+1;k<n;k++){
            ordinary[triples.size()]=word[i][j][k];
            triples.push_back({i,j,k});
        }
    }
    for(int skip=0;skip<n;skip++){
        int mask=0;
        for(int t=0;t<10;t++){
            auto [i,j,k]=triples[t];
            if(i!=skip && j!=skip && k!=skip)mask|=1<<t;
        }
        quads.push_back(mask);
    }
}
Tensor prefix_tensor(int mask) {
    Tensor t;
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) for(int k=0;k<n;k++)
        t[ix(i,j,k)]=(mask&word[i][j][k])?-4:5;
    for(int axis=0;axis<3;axis++)
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) for(int k=0;k<n;k++) {
            if(axis==0 && i)t[ix(i,j,k)]+=t[ix(i-1,j,k)];
            if(axis==1 && j)t[ix(i,j,k)]+=t[ix(i,j-1,k)];
            if(axis==2 && k)t[ix(i,j,k)]+=t[ix(i,j,k-1)];
        }
    return t;
}
Tensor replace_ray(Tensor t,int dest,int other){
    for(int j=0;j<n;j++)for(int k=0;k<n;k++)t[ix(dest,j,k)]+=t[ix(other,j,k)];
    for(int i=0;i<n;i++)for(int k=0;k<n;k++)t[ix(i,dest,k)]+=t[ix(i,other,k)];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)t[ix(i,j,dest)]+=t[ix(i,j,other)];
    return t;
}
bool visit(const Tensor& t,int depth,int limit,std::vector<unsigned char>& proof) {
    Coeff worst=0;
    int left=-1,right=-1;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int k=j;k<n;k++){
        Coeff value=t[ix(i,j,k)];
        if(value<worst) { worst=value; left=i; right=k; }
    }
    if(left<0) { proof.push_back(0); return true; }
    if(depth==limit || left==right)return false;
    proof.push_back(static_cast<unsigned char>(1+left*n+right));
    return visit(replace_ray(t,left,right),depth+1,limit,proof)
        && visit(replace_ray(t,right,left),depth+1,limit,proof);
}
void u32(std::ostream& s,uint32_t v){
    for(int i=0;i<4;i++)s.put(static_cast<char>((v>>(8*i))&255));
}
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    int start=std::stoi(argv[1]),stop=std::stoi(argv[2]),limit=std::stoi(argv[3]);
    if(start<0 || stop>59049 || stop<=start || limit<0 || limit>24)return 2;
    prepare();
    std::ofstream out(argv[4],std::ios::binary);
    out.write("FIVEv1",6);u32(out,start);u32(out,stop);u32(out,limit);
    long long count=0,good=0,nodes=0;
    for(int code=start;code<stop;code++){
        int c=code,arc_mask=0;
        bool arcs[n][n]{};
        for(auto [a,b]:pairs){
            int d=c%3;c/=3;
            if(d==2)std::swap(a,b);
            if(d){arcs[a][b]=true;arc_mask|=word[a][a][b];}
        }
        int possible=0;
        for(int i=0;i<10;i++){
            auto [a,b,c0]=triples[i];
            if((arcs[a][b]&&arcs[a][c0])||(arcs[b][a]&&arcs[b][c0])||
               (arcs[c0][a]&&arcs[c0][b]))continue;
            possible|=1<<i;
        }
        for(int m=possible;;m=(m-1)&possible){
            bool safe=true;
            int blocked=0;
            for(int q:quads){
                int missing=q&~m;
                if(!missing){safe=false;break;}
                if(pop(missing)==1)blocked|=missing;
            }
            if(safe && !(possible&~m&~blocked)){
                int mask=arc_mask;
                for(int i=0;i<10;i++)if(m&(1<<i))mask|=ordinary[i];
                std::vector<unsigned char> tree;
                bool ok=visit(prefix_tensor(mask),0,limit,tree);
                if(!ok)tree.clear();
                u32(out,mask);u32(out,tree.size());
                out.write(reinterpret_cast<const char*>(tree.data()),tree.size());
                count++;good+=ok;nodes+=tree.size();
            }
            if(!m)break;
        }
    }
    out.close();
    if(!out)return 1;
    std::cout<<"models "<<count<<" certified "<<good<<" remaining "<<count-good<<" nodes "<<nodes<<"\n";
}