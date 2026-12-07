// Enumerate all labeled partial triple systems up to permutations of 11 points.
// Output one increasing sequence of triple indices for each isomorphism class.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N = 11;
constexpr int T = 165;
using Triple = array<int,3>;
using Perm = array<int,N>;
using Key = array<unsigned char,18>;
using Sig = array<unsigned char,7>; // previous color, degree, <=5 unordered incident color pairs
array<Triple,T> triple;
int tri_index[N][N][N],pair_index[N][N];
uint64_t edges[T];

struct Hash {
    size_t operator()(const Key& key) const {
        uint64_t k=1469598103934665603ULL;
        for(auto v:key) k=(k^v)*1099511628211ULL;
        return k;
    }
};

struct Canon {
    int count;
    Key original;
    array<int,N> degrees{};
    array<array<unsigned char,5>,N> inc1{},inc2{};
    array<array<bool,N>,N> twins{};
    Key best{};
    Perm best_map{};

    explicit Canon(const Key& current,int size): count(size),original(current) {
        array<bool,T> present{};
        for(int i=0;i<count;i++) {
            auto t=triple[current[i]];present[current[i]]=true;
            for(int j=0;j<3;j++) {
                int a=t[j],slot=degrees[a]++;
                inc1[a][slot]=t[(j+1)%3]; inc2[a][slot]=t[(j+2)%3];
            }
        }
        for(int u=0;u<N;u++)for(int v=0;v<u;v++) {
            if(degrees[u]!=degrees[v])continue;
            bool works=true;
            for(int s=0;s<degrees[u];s++) {
                int a=inc1[u][s],b=inc2[u][s];
                if(a!=v && b!=v && !present[tri_index[v][a][b]]){works=false;break;}
            }
            twins[u][v]=twins[v][u]=works;
        }
        best.fill(255);
    }
    void visit(Perm colors) {
        Perm ids; iota(ids.begin(),ids.end(),0);
        int ncolors=1+*max_element(colors.begin(),colors.end());
        for(;;) {
            array<Sig,N> sig{};
            for(int v=0;v<N;v++) {
                sig[v][0]=colors[v];sig[v][1]=degrees[v];
                for(int i=0;i<degrees[v];i++) {
                    int a=colors[inc1[v][i]],b=colors[inc2[v][i]];
                    sig[v][2+i]=min(a,b)*N+max(a,b);
                }
                sort(sig[v].begin()+2,sig[v].begin()+2+degrees[v]);
            }
            sort(ids.begin(),ids.end(),[&](int a,int b){return sig[a]<sig[b];});
            int col=0;colors[ids[0]]=0;
            for(int j=1;j<N;j++){col+=(sig[ids[j]]!=sig[ids[j-1]]);colors[ids[j]]=col;}
            if(col+1==ncolors)break;
            ncolors=col+1;
        }
        int start=-1,end=-1;
        for(int i=0;i<N;) {
            int j=i+1;while(j<N&&colors[ids[j]]==colors[ids[i]])j++;
            bool alltwins=true;
            for(int l=i+1;l<j;l++)if(!twins[ids[i]][ids[l]])alltwins=false;
            if(!alltwins && (start<0 || j-i<end-start)){start=i;end=j;}
            i=j;
        }
        if(start<0){
            Perm img;
            for(int i=0;i<N;i++)img[ids[i]]=i;
            Key ans{};for(int i=0;i<count;i++){auto t=triple[original[i]];ans[i]=tri_index[img[t[0]]][img[t[1]]][img[t[2]]];}
            sort(ans.begin(),ans.begin()+count);
            if(ans<best){best=ans;best_map=img;}
            return;
        }
        for(int j=start;j<end;j++) {
            bool skip=false;for(int l=start;l<j;l++)if(twins[ids[j]][ids[l]])skip=true;
            if(skip)continue;
            Perm newcolors=colors;newcolors[ids[j]]=ncolors;visit(newcolors);
        }
    }
    Key key(){Perm c{};visit(c);return best;}
};
int main(int argc,char**argv) {
    if(argc<2){cerr<<"usage: enumerate output_directory [last_triple_count]\n";return 2;}
    string dir=argv[1];int maximum=argc>2?atoi(argv[2]):17;
    int p=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)pair_index[a][b]=pair_index[b][a]=p++;
    int t=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
        Triple pts={a,b,c};triple[t]=pts;
        edges[t]=(1ULL<<pair_index[a][b])|(1ULL<<pair_index[a][c])|(1ULL<<pair_index[b][c]);
        do{tri_index[pts[0]][pts[1]][pts[2]]=t;}while(next_permutation(pts.begin(),pts.end()));
        t++;
    }
    vector<Key> layer(1);
    for(int d=0;d<=maximum;d++){
        ofstream out(dir+"/layer-"+to_string(d)+".bin",ios::binary);
        // Every record occupies 18 bytes. Unused entries are zero.
        for(auto &k:layer)out.write(reinterpret_cast<const char*>(k.data()),k.size());
        out.close();
        cout<<d<<" "<<layer.size()<<endl;
        if(d==maximum)break;
        unordered_set<Key,Hash> next;
        for(const auto&k:layer){
            uint64_t used=0;for(int i=0;i<d;i++)used|=edges[k[i]];
            for(int j=0;j<T;j++)if(!(used&edges[j])){
                Key current=k;current[d]=j;
                next.insert(Canon(current,d+1).key());
            }
        }
        layer.assign(next.begin(),next.end());sort(layer.begin(),layer.end());
    }
}
