// Independent C++17 line-owner verifier. Uses the full projective line table;
// pivot-plane placement tests are unnecessary for this relaxation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Line=array<int,4>;
struct Space {
    array<int,729> neg{},repr{};
    array<array<int,729>,729> plus{};
    vector<int> points;
    vector<Line> lines;
    Space() {
        for (int a=0;a<729;a++) for(int b=0;b<729;b++)
            plus[a][b]=(a%3+b%3)%3+3*plus[a/3][b/3];
        for(int a=0;a<729;a++) {
            neg[a]=plus[a][a];repr[a]=min(a,neg[a]);
            if(a && repr[a]==a)points.push_back(a);
        }
        for(int x:points)for(int y:points)if(x<y) {
            Line line=get(x,y);
            if(line[0]==x && line[1]==y)lines.push_back(line);
        }
        assert(points.size()==364 && lines.size()==11011);
    }
    Line get(int a,int b)const {
        Line l={a,b,repr[plus[a][b]],repr[plus[a][neg[b]]]};sort(l.begin(),l.end());return l;
    }
};
struct Geometry {
    const Space &s;
    int board,orb,z,n;
    vector<int> K,degree;
    array<int,4> high,miss;
    array<int,729> mark,ax;
    array<bool,729> ordinary{},axisKnown{},axisPositive{};
    vector<int> potential;vector<vector<int>> internal;
    set<pair<int,int>> joined;
    int extra;
    struct Option {Line line;vector<int> unknownAxes;};
    vector<Option> options;
    Geometry(const Space &space,const string&row):s(space) {
        istringstream in(row);in>>board>>orb>>z>>n;mark.fill(-1);ax.fill(0);
        for(int i=0;i<n;i++){int v;in>>v;K.push_back(v);mark[v]=i;degree.push_back(i<15?3:9);}
        for(int &u:high){in>>u;degree[u]=12;}
        int p;in>>p;assert(5+n-15-p==2);
        vector<array<int,4>> Q(p);for(auto&q:Q)for(int&u:q)in>>u;for(int&m:miss)in>>m;
        for(int v:s.points)if(v!=z){auto L=s.get(z,v);ax[v]=729;for(int a:L)if(a!=z)ax[v]=min(ax[v],a);}
        for(int v:K)axisPositive[ax[v]]=true;
        auto charge=[&](int a){assert(a!=z && mark[a]==-1 && !ordinary[a]);ordinary[a]=true;axisKnown[ax[a]]=true;};
        for(auto &q:Q) {
            set<int> rest;
            for(int i=0;i<4;i++){degree[q[i]]--;for(int j=0;j<i;j++){
                joined.insert(minmax(q[i],q[j]));
                for(int a:s.get(K[q[i]],K[q[j]]))if(mark[a]==-1)rest.insert(a);
            }}
            assert(rest.size()==9);for(int a:rest)charge(a);
        }
        for(int i=0;i<4;i++)for(int u=0;u<n;u++){
            int h=high[i];
            if(u==h||u==miss[i]||joined.count(minmax(h,u)))continue;
            joined.insert(minmax(h,u));degree[h]--;degree[u]--;
            for(int a:s.get(K[h],K[u]))if(mark[a]<0)charge(a);
        }
        set<int> axes;for(int v:s.points)if(v!=z)axes.insert(ax[v]);
        assert(axes.size()==121 && *min_element(degree.begin(),degree.end())>=0);
        extra=78-count(axisKnown.begin(),axisKnown.end(),true);
        for(int a:axes) {
            assert(!(axisKnown[a] && axisPositive[a]));
            if(!axisKnown[a] && !axisPositive[a])potential.push_back(a);
        }
        for(auto &l:s.lines) {
            bool ok=true;vector<int> m,required;
            for(int v:l){
                if(v==z || ordinary[v]){ok=false;break;}
                if(mark[v]>=0) {m.push_back(mark[v]);if(!degree[mark[v]])ok=false;}
                else if(axisPositive[ax[v]])ok=false;
                else if(!axisKnown[ax[v]])required.push_back(ax[v]);
            }
            if(!ok || int(required.size())>extra)continue;
            if(m.size()>2)throw logic_error("cap violated");
            if(m.size()==2 && (joined.count(minmax(m[0],m[1])) ||
                 find(high.begin(),high.end(),m[0])!=high.end() || find(high.begin(),high.end(),m[1])!=high.end()))continue;
            options.push_back({l,required});
        }
    }
    int64_t cases=0,domains=0,passes=0,nodes=0;
    void check() {
        cases++;
        vector<vector<int>> owner(729);
        vector<int> need(729);vector<int> nonpivotPoints;
        for(int v:s.points) {
            if(mark[v]>=0)need[v]=degree[mark[v]];
            else if(v!=z && axisKnown[ax[v]] && !ordinary[v]){need[v]=1;nonpivotPoints.push_back(v);}
        }
        for(int i=0;i<int(options.size());i++) {
            bool ok=true;for(int a:options[i].unknownAxes)if(!axisKnown[a]){ok=false;break;}
            if(ok)for(int v:options[i].line)owner[v].push_back(i);
        }
        for(int v:s.points)if(int(owner[v].size())<need[v])return;
        domains++;
        if(search(owner,need,nonpivotPoints))passes++;
    }
    bool search(const vector<vector<int>>& owner,vector<int>&need,const vector<int>&remaining) {
        nodes++;vector<int> best;int size=99999;
        auto available=[&](int id){for(int p:options[id].line)if(need[p]==0)return false;return true;};
        for(int p:remaining)if(need[p]){
            vector<int> cand;
            for(int id:owner[p])if(available(id)){cand.push_back(id);if(int(cand.size())>=size)break;}
            if(cand.empty())return false;
            if(int(cand.size())<size){size=cand.size();best.swap(cand);}
        }
        if(size==99999){for(int v:K)if(need[v])return false;return true;}
        for(int id:best) {
            for(int p:options[id].line)need[p]--;
            if(search(owner,need,remaining))return true;
            for(int p:options[id].line)need[p]++;
        }
        return false;
    }
    void pick(int start,int remaining){
        if(!remaining){check();return;}
        for(int j=start;j+remaining<=int(potential.size());j++){
            axisKnown[potential[j]]=true;pick(j+1,remaining-1);axisKnown[potential[j]]=false;
        }
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    ifstream in(argv[1]);string row;Space s;int id=0;
    while(getline(in,row)) {
        Geometry g(s,row);g.pick(0,g.extra);
        cout<<id++<<' '<<g.board<<' '<<g.z<<' '<<g.extra<<' '<<g.cases<<' '<<g.domains<<' '<<g.nodes<<' '<<g.passes<<endl;
    }
}
