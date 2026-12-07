#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N=2187,M=3481;
static uint16_t sumTable[N][N];
array<int,N> neg{},fixedSign{};
int add(int x,int y){return sumTable[x][y];}
int diff(int x,int y){return add(x,neg[y]);}
int direction(int x,int y){int d=diff(x,y);return min(d,neg[d]);}
void check(bool v,const char* s){if(!v)throw runtime_error(s);}
struct Anchor{uint16_t mark,point;};
using Index=unordered_map<int,vector<Anchor>>;
int key(int x,int y,int z){
    int a=diff(y,x),b=diff(z,x);if(b<a)swap(a,b);return a*N+b;
}
void indexTriangle(Index& index,int m,int x,int y,int z){
    for(auto a:{array<int,3>{x,y,z},{y,x,z},{z,x,y}})
        index[key(a[0],a[1],a[2])].push_back({(uint16_t)m,(uint16_t)a[0]});
}
struct Witness{int left,right,shift,x,y,z,side,inside,outside;};
int main(int argc,char**argv){
    check(argc==6,"usage: physical signed-table signed-mask gains output");
    vector<uint8_t> flags(N*M),mask((N*N+7)/8);
    {ifstream in(argv[1],ios::binary);in.read((char*)flags.data(),flags.size());check(bool(in)&&in.peek()==EOF,"flag length");}
    {ifstream in(argv[3],ios::binary);in.read((char*)mask.data(),mask.size());check(bool(in)&&in.peek()==EOF,"mask length");}
    for(int a=0;a<N;a++)for(int b=0;b<N;b++)sumTable[a][b]=(a%3+b%3)%3+3*sumTable[a/3][b/3];
    for(int a=0;a<N;a++)neg[a]=add(a,a);
    fixedSign.fill(-1);{int a,b;ifstream in(argv[2]);while(in>>a>>b)fixedSign[a]=b;}
    vector<vector<int>> base(M);Index native;
    for(int v=0;v<N*M;v++)if(flags[v]==1)base[v/N].push_back(v%N);
    for(int m=0;m<M;m++)for(size_t i=0;i<base[m].size();i++)
        for(size_t j=i+1;j<base[m].size();j++)for(size_t l=j+1;l<base[m].size();l++)
            indexTriangle(native,m,base[m][i],base[m][j],base[m][l]);
    ifstream input(argv[4]);ofstream output(argv[5]);int root,gains;
    while(input>>root>>gains){
        int d=root/N;check(root%N==0&&fixedSign[d]<0,"not an open short direction");
        Index newly;map<int,vector<int>> group;vector<array<int,4>> fresh;
        for(int i=0,v;i<gains;i++){input>>v;check(flags[v]==0,"gain not new");group[v/N].push_back(v%N);}
        for(auto& [m,vs]:group){
            vector<int> known=base[m];
            for(int z:vs){
                for(size_t i=0;i<known.size();i++)for(size_t j=i+1;j<known.size();j++){
                    int x=known[i],y=known[j];indexTriangle(newly,m,x,y,z);fresh.push_back({m,x,y,z});
                }
                known.push_back(z);
            }
            vs=move(known);
        }
        auto points=[&](int m)->const vector<int>&{auto it=group.find(m);return it==group.end()?base[m]:it->second;};
        map<int,Witness> forced;map<int,Witness> contrad;long long checks=0;
        for(auto [m,x,y,z]:fresh){
            int t=add(add(x,y),z);array<int,3> axes={direction(x,y),direction(x,z),direction(y,z)};
            int target=N*min({axes[0],axes[1],axes[2]})+t;
            if(target==root)continue;
            bool established=false,impossible=false;
            for(auto q:axes){
                if(fixedSign[q]==t)established=true;
                int cell=q*N+t;
                if((fixedSign[q]>=0&&fixedSign[q]!=t)||(q==d&&t!=0)||(mask[cell/8]&(1<<(cell%8))))impossible=true;
            }
            if(established){check(!impossible,"fixed signs inconsistent with frozen mask");continue;}
            if(forced.count(target)||contrad.count(target))continue;
            int signature=key(x,y,z);
            for(const Index* index:{&native,&newly}){
                auto it=index->find(signature);if(it==index->end())continue;
                for(auto pivot:it->second){
                    int n=pivot.mark,r=diff(pivot.point,x);
                    if(n==m&&r==0)continue;
                    int side=0,pos=-1,ext=-1;checks++;
                    for(int v:points(m)){
                        int w=add(v,r);if(flags[n*N+w]==2){pos=v;ext=w;break;}
                    }
                    if(pos<0)for(int w:points(n)){
                        int v=diff(w,r);if(flags[m*N+v]==2){pos=w;ext=v;side=1;break;}
                    }
                    if(pos<0)continue;
                    auto& result=impossible?contrad:forced;
                    result.emplace(target,Witness{m,n,r,x,y,z,side,pos,ext});
                    break;
                }
                if(forced.count(target)||contrad.count(target))break;
            }
        }
        output<<root<<" "<<gains<<" "<<checks<<" "<<forced.size()<<" "<<contrad.size();
        for(auto ptr:{&forced,&contrad})for(auto [k,w]:*ptr)
            output<<" "<<k<<" "<<w.left<<" "<<w.right<<" "<<w.shift<<" "<<w.x<<" "<<w.y<<" "<<w.z<<" "<<w.side<<" "<<w.inside<<" "<<w.outside;
        output<<"\n";output.flush();
    }
    check(input.eof()&&bool(output),"I/O failure");
}
