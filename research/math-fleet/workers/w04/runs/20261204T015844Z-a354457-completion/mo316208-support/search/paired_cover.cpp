// Primary high slots must be used once. Secondary low slots may be used at most once.
#include <algorithm>
#include <chrono>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Row { int id, kind; vector<int> columns; vector<pair<int,int>> edges; };
struct Node { int left,right,up,down,column,row; };
vector<Row> rows;
vector<Node> nodes;
vector<int> sizes,parents,weights,undo,chosen;
int used[4]={}; long long steps=0; bool expired=false;
chrono::steady_clock::time_point deadline;
int root(int x){while(x!=parents[x]) x=parents[x]; return x;}
bool join(int x,int y){
    x=root(x); y=root(y); if(x==y) return false;
    if(weights[x]<weights[y]) swap(x,y);
    undo.push_back(y);parents[y]=x;weights[x]+=weights[y];return true;
}
void roll_back(size_t mark){while(undo.size()>mark){int y=undo.back();undo.pop_back();weights[parents[y]]-=weights[y];parents[y]=y;}}
void cover(int c){
    nodes[nodes[c].left].right=nodes[c].right;nodes[nodes[c].right].left=nodes[c].left;
    for(int r=nodes[c].down;r!=c;r=nodes[r].down){
        for(int j=nodes[r].right;j!=r;j=nodes[j].right){
            nodes[nodes[j].up].down=nodes[j].down;nodes[nodes[j].down].up=nodes[j].up;--sizes[nodes[j].column];
        }
    }
}
void uncover(int c){
    for(int r=nodes[c].up;r!=c;r=nodes[r].up){
        for(int j=nodes[r].left;j!=r;j=nodes[j].left){
            ++sizes[nodes[j].column];nodes[nodes[j].up].down=j;nodes[nodes[j].down].up=j;
        }
    }
    nodes[nodes[c].left].right=c;nodes[nodes[c].right].left=c;
}
bool search(){
    if(expired) return false;
    if((++steps%4096)==0 && chrono::steady_clock::now()>=deadline){expired=true;return false;}
    int c=nodes[0].right;
    if(c==0) return used[2]==used[3];
    for(int p=nodes[c].right;p;p=nodes[p].right)if(sizes[p]<sizes[c])c=p;
    if(sizes[c]==0)return false;
    cover(c);
    for(int k=nodes[c].down;k!=c;k=nodes[k].down){
        Row &r=rows[nodes[k].row]; if(r.kind>=2 && used[r.kind]==4)continue;
        size_t mark=undo.size();bool acyclic=true;
        for(auto [a,b]:r.edges)if(!join(a,b)){acyclic=false;break;}
        if(acyclic){
            ++used[r.kind];chosen.push_back(r.id);
            for(int j=nodes[k].right;j!=k;j=nodes[j].right)cover(nodes[j].column);
            if(search())return true;
            for(int j=nodes[k].left;j!=k;j=nodes[j].left)uncover(nodes[j].column);
            --used[r.kind];chosen.pop_back();
        }
        roll_back(mark);if(expired)break;
    }
    uncover(c);return false;
}
int main(int argc,char **argv){
    int nc,np,nv,nr;cin>>nc>>np>>nv>>nr;
    parents.resize(nv);iota(parents.begin(),parents.end(),0);weights.assign(nv,1);sizes.assign(nc+1,0);nodes.resize(nc+1);
    for(int i=0;i<=nc;++i)nodes[i]={i<=np?(i+np)%(np+1):i,i<=np?(i+1)%(np+1):i,i,i,i,-1};
    for(int i=0;i<nr;i++){
        Row r;int n;cin>>r.id>>r.kind>>n;while(n--){int c;cin>>c;r.columns.push_back(c+1);}
        cin>>n;while(n--){int a,b;cin>>a>>b;r.edges.emplace_back(a,b);}rows.push_back(r);
    }
    int secs=stoi(argv[1]),seed=stoi(argv[2]);mt19937 gen(seed);shuffle(rows.begin(),rows.end(),gen);
    for(int i=0;i<nr;++i){auto &cs=rows[i].columns;int base=nodes.size(),sz=cs.size();
        for(int j=0;j<sz;++j){int c=cs[j],k=nodes.size();nodes.push_back({base+(j+sz-1)%sz,base+(j+1)%sz,nodes[c].up,c,c,i});nodes[nodes[c].up].down=k;nodes[c].up=k;++sizes[c];}
    }
    deadline=chrono::steady_clock::now()+chrono::seconds(secs);bool found=search();
    cout<<"{\"status\":\""<<(found?"candidate":expired?"unknown":"infeasible")<<"\",\"nodes\":"<<steps<<",\"seconds\":"<<secs<<",\"seed\":"<<seed<<",\"row_ids\":[";
    for(size_t i=0;i<chosen.size();++i)cout<<(i?",":"")<<chosen[i];cout<<"]}\n";
}
