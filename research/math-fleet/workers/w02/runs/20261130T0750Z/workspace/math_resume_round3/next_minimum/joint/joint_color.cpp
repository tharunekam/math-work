#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <vector>

using Clock = std::chrono::steady_clock;
struct Search {
    std::vector<std::vector<int>> graph;
    std::vector<int> colors;
    std::vector<std::array<int,5>> counts;
    std::vector<int> forbidden;
    int limit, nodes=0;
    Clock::time_point deadline;
    bool stopped=false;
    void paint(int v, int color, int direction) {
        colors[v] = direction==1 ? color : -1;
        for (int u: graph[v]) {
            int &n=counts[u][color];
            n+=direction;
            if (direction==1 && n==1) forbidden[u] |= 1<<color;
            if (direction==-1 && n==0) forbidden[u] ^= 1<<color;
        }
    }
    bool recurse(int left, int used) {
        if (!left) return true;
        if (++nodes>limit || ((nodes&63)==0 && Clock::now()>deadline)) {
            stopped=true;
            return false;
        }
        int best=-1, score=-1;
        for (int v=0; v<(int)colors.size(); ++v) if (colors[v]<0) {
            if (forbidden[v]==31) return false;
            int rank=1000*__builtin_popcount((unsigned)forbidden[v])+(int)graph[v].size();
            if (rank>score) {score=rank; best=v;}
        }
        for (int a=0; a<std::min(used+1,5); ++a) if (!(forbidden[best] & (1<<a))) {
            paint(best,a,1);
            if (recurse(left-1,std::max(used,a+1))) return true;
            paint(best,a,-1);
            if (stopped) break;
        }
        return false;
    }
    int solve(const std::vector<int>& fixed, int maxnodes, int milliseconds) {
        int n=graph.size(), left=n, used=0;
        colors.assign(n,-1); counts.assign(n,{}); forbidden.assign(n,0);
        nodes=0; stopped=false; limit=maxnodes;
        deadline=Clock::now()+std::chrono::milliseconds(milliseconds);
        for (int v=0;v<n;++v) if (fixed[v]>=0) {
            if (forbidden[v] & (1<<fixed[v])) return 0;
            paint(v,fixed[v],1); --left; used=std::max(used,fixed[v]+1);
        }
        if (recurse(left,used)) return 1;
        return stopped ? -1 : 0;
    }
};
int main() {
    std::ios::sync_with_stdio(false);
    int n,m;
    while (std::cin>>n>>m) {
        Search s; s.graph.resize(n);
        for (int i=0,u,v;i<m;++i) {std::cin>>u>>v; s.graph[u].push_back(v);s.graph[v].push_back(u);}
        std::vector<int> fixed(n); for (int& c:fixed) std::cin>>c;
        int marked=s.solve(fixed,1000000,800), other=-2;
        if (marked!=1) other=s.solve(std::vector<int>(n,-1),3500000,1800);
        std::cout<<marked<<' '<<other;
        if (marked==1 || other==1) for (int c:s.colors) std::cout<<' '<<c;
        std::cout<<std::endl;
    }
}
