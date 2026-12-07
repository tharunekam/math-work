#include <algorithm>
#include <array>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <unordered_map>
using namespace std;
constexpr int N=2187,M=3481,T=N*M;
const uint8_t* flags;
const int* labels;
const int* nextSite;
template<class V> const V* mapLedger(const char* path) {
    const int fd=open(path,O_RDONLY);
    struct stat st{};
    if(fd<0 || fstat(fd,&st) || st.st_size!=static_cast<off_t>(T*sizeof(V)))
        throw runtime_error("wrong physical ledger length");
    void* p=mmap(nullptr,st.st_size,PROT_READ,MAP_SHARED,fd,0);
    close(fd);
    if(p==MAP_FAILED)throw runtime_error("ledger mmap failed");
    return static_cast<const V*>(p);
}
vector<int> positives,baseCount(M),fixedSum(N,-1),negv(N);
uint16_t sumv[N][N];
void require(bool b,const char* msg){if(!b)throw runtime_error(msg);}
template<class X> void raw(const char* path,vector<X>& dst){ifstream f(path,ios::binary);f.read(reinterpret_cast<char*>(dst.data()),dst.size()*sizeof(X));require(bool(f)&&f.peek()==EOF,"bad bytes");}
struct Edge {int m,x,y,z,total,positiveSource;};
vector<int> cellIndex(T,-1);
struct Arc{int other,edge,next;};
struct Overlay {
    bool record;
    vector<int>& idx=cellIndex;
    vector<int> ids,par,sz,sgn,site; vector<int> graph;vector<Arc> arcs;vector<Edge> edges;
    explicit Overlay(bool save):record(save){for(auto v:{&ids,&par,&sz,&sgn,&site})v->reserve(100000);if(record){graph.reserve(100000);arcs.reserve(145000);edges.reserve(72500);}}
    ~Overlay(){for(int c:ids)idx[c]=-1;}
    int get(int v){
        int c=labels[v];if(idx[c]>=0)return idx[c];
        int i=static_cast<int>(ids.size());idx[c]=i;ids.push_back(c);par.push_back(i);sz.push_back(1);sgn.push_back(flags[c]);site.push_back(c);if(record)graph.push_back(-1);return i;
    }
    int root(int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;}
    pair<int,int> unify(const Edge& edge){
        int py=edge.m*N+edge.y,pz=edge.m*N+edge.z;int a=get(py),b=get(pz),u=root(a),v=root(b);
        if(u==v || (sgn[u] && sgn[u]==sgn[v]))return {-1,-1};
        if(record){int k=edges.size();edges.push_back(edge);arcs.push_back({b,k,graph[a]});graph[a]=arcs.size()-1;arcs.push_back({a,k,graph[b]});graph[b]=arcs.size()-1;}
        if(sgn[u] && sgn[v] && sgn[u]!=sgn[v])return sgn[u]==1?make_pair(site[u],site[v]):make_pair(site[v],site[u]);
        if(sz[u]<sz[v])swap(u,v);
        par[v]=u;sz[u]+=sz[v];
        if(!sgn[u]){sgn[u]=sgn[v];site[u]=site[v];}
        return {-1,-1};
    }
    void path(int va,int vb,set<int>& proof){
        int a=idx.at(labels[va]),b=idx.at(labels[vb]);if(a==b)return;
        require(a>=0 && b>=0,"no endpoints");
        vector<int> prev(ids.size(),-1),step(ids.size(),-1),q{a};prev[a]=a;
        for(size_t i=0;i<q.size()&&prev[b]<0;i++)for(int at=graph[q[i]];at>=0;at=arcs[at].next){int v=arcs[at].other;if(prev[v]<0){prev[v]=q[i];step[v]=arcs[at].edge;q.push_back(v);}}
        require(prev[b]>=0,"no tree path");for(int v=b;v!=a;v=prev[v])proof.insert(step[v]);
    }
    
};
int main(int argc,char** argv){
    require(argc==8,"usage flags.u8 classes.u32 fixed.tsv signed.bin roots.txt output.tsv members.i32");
    flags=mapLedger<uint8_t>(argv[1]);labels=mapLedger<int>(argv[2]);nextSite=mapLedger<int>(argv[7]);
    for(int v=T-1;v>=0;v--){
        int c=labels[v];require(c>=0&&c<T,"invalid class");
        require(c<=v && labels[c]==c && flags[c]==flags[v],"invalid physically rooted class");
        if(flags[v]==1){positives.push_back(v);baseCount[v/N]++;}
    }
    sort(positives.begin(),positives.end());
    for(int a=0;a<N;a++)for(int b=0;b<N;b++)sumv[a][b]=(a%3+b%3)%3+3*sumv[a/3][b/3];
    for(int a=0;a<N;a++)negv[a]=sumv[a][a];
    ifstream sf(argv[3]);int d,t;while(sf>>d>>t)fixedSum[d]=t;
    vector<uint8_t> mask((N*N+7)/8);raw(argv[4],mask);ifstream roots(argv[5]);ofstream out(argv[6]);require(bool(roots)&&bool(out),"input/output error");
    set<array<int,3>> originalMoves;
    for(int d=1;d<N;d++)if(fixedSum[d]>=0)for(int q:{d,negv[d]}){
        int t=fixedSum[d],r=sumv[t][negv[q]];originalMoves.insert({min(q,r),max(q,r),t});
    }
    int k,count;while(roots>>k>>count){
        require(count>0&&count<14,"wrong number of added signed families");
        set<array<int,3>> offsets;
        array<int,N> locallyFixed{};
        for(int j=0;j<count;j++){
            int key;require(bool(roots>>key),"missing signed host entry");
            int d=key/N,t=key%N;set<int> arms;
            for(int e:{d,int(sumv[d][t]),int(sumv[d][negv[t]])})arms.insert(min(e,negv[e]));
            require(*arms.begin()==d && !arms.count(0) && arms.size()==(t?3u:1u),"noncanonical signed root");
            for(int e:arms){
                require(fixedSum[e]<0 && !locallyFixed[e] && !(mask[(e*N+t)/8]&(1<<((e*N+t)%8))),"overlap or excluded row");
                locallyFixed[e]=1;
                for(int q:{e,negv[e]}){
                    int z=sumv[t][negv[q]];require(z && q!=z,"bad line coordinates");
                    offsets.insert({min(q,z),max(q,z),t});
                }
            }
        }
        const vector<array<int,3>> addedOffsets(offsets.begin(),offsets.end());
        set<array<int,3>> moveSet=originalMoves;moveSet.insert(offsets.begin(),offsets.end());
        const vector<array<int,3>> moves(moveSet.begin(),moveSet.end());
        for(bool record : {false,true}){
        Overlay o(record);set<int> proof;int pos=-1,ext=-1;long long checked=0;
        for(int v:positives){
            int m=v/N,x=v%N;for(auto [a,b,t]:addedOffsets){
                int y=sumv[x][a],z=sumv[x][b];if(labels[m*N+y]==labels[m*N+z])continue;
                checked++;
                auto hit=o.unify({m,x,y,z,t,v});if(hit.first>=0){pos=hit.first;ext=hit.second;break;}
            }
            if(pos>=0)break;
        }
        
        vector<char> consumed;int layers=0;
        for(;pos<0;){
            const size_t upper=o.ids.size();consumed.resize(upper,0);bool grew=false;
            for(size_t j=0;j<upper&&pos<0;j++){
                if(consumed[j]||flags[o.ids[j]]||o.sgn[o.root(int(j))]!=1)continue;
                consumed[j]=1;grew=true;
                int anchor=o.site[o.root(int(j))];
                require(flags[anchor]==1,"missing original positive witness");
                for(int v=o.ids[j];v>=0&&pos<0;v=nextSite[v]){
                    int m=v/N,x=v%N;
                    for(auto step:moves){
                        int y=sumv[x][step[0]],z=sumv[x][step[1]];
                        if(labels[m*N+y]==labels[m*N+z])continue;
                        checked++;
                        auto hit=o.unify({m,x,y,z,step[2],anchor});
                        if(hit.first>=0){pos=hit.first;ext=hit.second;break;}
                    }
                }
            }
            if(!grew)break;layers++;
        }
        vector<int> cap;int capMark=-1,derived=0;
        if(pos>=0){if(!record)continue;o.path(pos,ext,proof);}
        else{
            vector<vector<int>> added(M);
            for(int j=0;j<int(o.ids.size());j++)if(!flags[o.ids[j]] && o.sgn[o.root(j)]==1)
                for(int v=o.ids[j];v>=0;v=nextSite[v]){added[v/N].push_back(v);derived++;}
            for(int m=0;m<M && capMark<0;m++)if(baseCount[m]+added[m].size()>27){
                capMark=m;
                if(!record)break;
                for(int v=m*N;v<(m+1)*N;v++)if(flags[v]==1)cap.push_back(v);
                for(int v:added[m]){
                    if(cap.size()==28)break;
                    o.path(v,o.site[o.root(o.idx.at(labels[v]))],proof);cap.push_back(v);
                }
                require(cap.size()==28,"invalid capacity certificate");
            }
        }
        if(!record && capMark>=0)continue;
        out<<k<<" "<<checked<<" "<<derived<<" ";
        if(ext>=0)out<<"E "<<pos<<" "<<ext;
        else if(capMark>=0){out<<"C "<<capMark;for(auto p:cap)out<<" "<<p;}
        else{out<<"U\n";out.flush();break;}
        set<int> pending=proof;
        while(!pending.empty()){
            int e=*pending.rbegin();pending.erase(e);const auto& w=o.edges[e];int x=w.m*N+w.x;
            if(flags[x]==1)continue;
            set<int> premise;o.path(x,w.positiveSource,premise);
            for(int pr:premise){require(pr<e,"antecedent path must predate its dependent link");if(proof.insert(pr).second)pending.insert(pr);}
        }
        out<<" "<<proof.size();for(int e:proof){auto w=o.edges[e];out<<" "<<w.m<<" "<<w.x<<" "<<w.y<<" "<<w.z<<" "<<w.total<<" "<<w.positiveSource;}out<<"\n";out.flush();break;
        }
    }
    require(roots.eof()&&bool(out),"failed to read or write records");
}
