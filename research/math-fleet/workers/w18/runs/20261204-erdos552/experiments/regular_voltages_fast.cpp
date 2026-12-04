// Independent cyclic/dihedral regular-voltage C4-cover checker, q <= 15.
// The incremental invariant is that the products already formed along
// two-edge paths from any i to any j are distinct. No four-cycle list is used.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using namespace std;
const int L = 16;
int q, ms, prodtab[L][L], inverse_of[L], a[L][L];
unsigned used[L][L];
vector<pair<int,int>> vars;
long long nodes = 0, maxnodes;
int started = 0, done = 0;
bool limit_reached = false;
chrono::steady_clock::time_point start_time;

// Changing an edge adds, for each incident assigned edge, one new two-step
// product to the corresponding ordered pair. Both orientations are recorded.
bool can_set(int i, int j, int z) {
    int iz = inverse_of[z];
    for (int k=0;k<q;++k) {
        if (k==i || k==j) continue;
        if (a[j][k]>=0 && (used[i][k] & (1u<<prodtab[z][a[j][k]]))) return false;
        if (a[i][k]>=0 && (used[j][k] & (1u<<prodtab[iz][a[i][k]]))) return false;
    }
    return true;
}

void toggle_edge(int i,int j,int z,bool put) {
    int iz = inverse_of[z];
    for (int k=0;k<q;++k) {
        if (k==i || k==j) continue;
        if (a[j][k]>=0) {
            int t=prodtab[z][a[j][k]];
            used[i][k]^=1u<<t; used[k][i]^=1u<<inverse_of[t];
        }
        if (a[i][k]>=0) {
            int t=prodtab[iz][a[i][k]];
            used[j][k]^=1u<<t; used[k][j]^=1u<<inverse_of[t];
        }
    }
    a[i][j]=put?z:-1; a[j][i]=put?iz:-1;
}

bool search(int depth) {
    if ((++nodes & 1023)==0 &&
        (nodes>=maxnodes || chrono::duration_cast<chrono::milliseconds>(
          chrono::steady_clock::now()-start_time).count()>=ms)) {
        limit_reached=true; return false;
    }
    if(depth==(int)vars.size()) return true;
    int pick=-1,best=q+1; unsigned choices=0;
    for(int h=depth;h<(int)vars.size();++h) {
        auto [i,j]=vars[h]; unsigned mask=0;
        for(int z=0;z<q;++z) if(can_set(i,j,z)) mask|=1u<<z;
        int count=__builtin_popcount(mask);
        if(!count)return false;
        if(count<best){pick=h;best=count;choices=mask;}
    }
    swap(vars[depth],vars[pick]); auto [i,j]=vars[depth];
    for(int z=0;z<q;++z)if(choices&(1u<<z)) {
        toggle_edge(i,j,z,true);
        if(search(depth+1))return true;
        toggle_edge(i,j,z,false);
        if(limit_reached)break;
    }
    swap(vars[depth],vars[pick]);return false;
}

int main(int argc,char **argv) {
    if(argc!=6){cerr<<"usage: binary group q milliseconds node_limit output.json\n";return 2;}
    string group=argv[1];q=atoi(argv[2]);ms=atoi(argv[3]);maxnodes=atoll(argv[4]);
    if(q<3 || q>=L || (group!="cyclic" && group!="dihedral" && group!="elementary2"))return 2;
    if(group=="dihedral" && q%2)return 2;
    if(group=="elementary2" && (q&(q-1)))return 2;
    for(int i=0;i<q;i++)for(int j=0;j<q;j++) {
        if(group=="cyclic")prodtab[i][j]=(i+j)%q;
        else if(group=="elementary2")prodtab[i][j]=i^j;
        else {int m=q/2;
              prodtab[i][j]=(i%m+(i/m?-1:1)*(j%m)+m)%m+((i/m)^(j/m))*m;}
    }
    for(int i=0;i<q;i++)for(int j=0;j<q;j++)if(prodtab[i][j]==0)inverse_of[i]=j;
    start_time=chrono::steady_clock::now(); bool found=false;
    // Enumerate the missing two group elements in the sorted distinguished row.
    for(int x=q-2;x>=0 && !found && !limit_reached;--x)
      for(int y=q-1;y>x && !found && !limit_reached;--y) {
        ++started;
        for(int i=0;i<q;i++)for(int j=0;j<q;j++){a[i][j]=-1;used[i][j]=0;}
        for(int j=1;j<q;j++) toggle_edge(0,j,0,true);
        int j=2;
        for(int z=0;z<q;z++)if(z!=x && z!=y) {
            if(!can_set(1,j,z))return 3;
            toggle_edge(1,j++,z,true);
        }
        vars.clear();for(int i=2;i<q;i++)for(int k=i+1;k<q;k++)vars.push_back({i,k});
        found=search(0);
        if(!found && !limit_reached)++done;
    }
    const char* status=found?"FOUND":(limit_reached?"UNKNOWN_LIMIT":"EXHAUSTED");
    auto elapsed=chrono::duration<double>(chrono::steady_clock::now()-start_time).count();
    ofstream out(argv[5]);out<<"{\n  \"group\": \""<<group<<"\", \"q\": "<<q
      <<", \"status\": \""<<status<<"\",\n  \"nodes\": "<<nodes
      <<", \"patterns_started\": "<<started<<", \"patterns_completed\": "<<done
      <<", \"patterns_total\": "<<q*(q-1)/2<<",\n  \"seconds\": "<<elapsed
      <<", \"limit_ms\": "<<ms<<", \"node_limit\": "<<maxnodes
      <<", \"formal_status\": \"NOT_LEAN_CERTIFIED\",\n  \"matrix\": ";
    if(!found)out<<"null";else {out<<"[\n";for(int i=0;i<q;i++){
        out<<"    [";for(int j=0;j<q;j++){if(j)out<<", ";out<<a[i][j];}
        out<<"]"<<(i+1==q?"\n":",\n");}out<<"  ]";}
    out<<"\n}\n";
    cout<<group<<" q="<<q<<" "<<status<<" patterns="<<done<<"/"<<q*(q-1)/2
        <<" nodes="<<nodes<<" seconds="<<elapsed<<"\n";
}
