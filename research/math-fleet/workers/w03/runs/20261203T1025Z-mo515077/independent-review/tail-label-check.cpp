// Validate archived distances and build independently selected component signatures using union-find.
#include "../tail-diagnostic/quotient_index.hpp"
#include <array>
#include <map>
#include <unordered_map>
using Signature = std::array<int,15>;

static void check(bool condition) {
    if (!condition) throw std::runtime_error("archive check failed");
}

class Components {
    std::vector<int> roots;
public:
    explicit Components(size_t count) : roots(count,-1) {}
    int find(int x) {
        int root=x;
        while (roots[root]>=0) root=roots[root];
        while (x!=root) {
            int next=roots[x];
            roots[x]=root;
            x=next;
        }
        return root;
    }
    void join(int a,int b) {
        a=find(a); b=find(b);
        if (a==b) return;
        if (roots[a]>roots[b]) std::swap(a,b);
        roots[a]+=roots[b];
        roots[b]=a;
    }
};

int main(int argc,char **argv) {
    check(argc>=3);
    int n=std::stoi(argv[1]);
    Quotient q(n);
    int size=int(q.size());
    std::vector<uint8_t> dist(size), face(size);
    std::cin.read(reinterpret_cast<char*>(dist.data()),size);
    check(std::cin.gcount()==size && std::cin.peek()==EOF);
    std::vector<int> s(size);
    for (int v=0;v<size;++v) s[v]=int(q.rotation_neighbor(v/n,v%n));
    auto plus=[&](int v) { return (v/n)*n + (v%n+1)%n; };
    auto minus=[&](int v) { return (v/n)*n + (v%n+n-1)%n; };
    auto r=[&](int v) { return plus(s[v]); };
    int diameter=*std::max_element(dist.begin(),dist.end());
    std::vector<int> h(diameter+1),tr(diameter+1),st(diameter+1);
    for (int v=0;v<size;++v) {
        int level=dist[v];
        check((level==0)==(v==int(q.identity())));
        ++h[level];
        if (v/n==q.identity_rank()) ++tr[level];
        if (v/n==q.rotation_rank()) ++st[level];
        bool pred=false;
        for (int w : {s[v],plus(v),minus(v)}) {
            check(std::abs(int(dist[w])-level)<=1);
            pred|=dist[w]+1==level;
        }
        check(pred || level==0);
        int x=r(v),y=r(x);
        check(r(y)==v);
        face[v]=std::min({dist[v],dist[s[v]],dist[x],dist[s[x]],dist[y],dist[s[y]]});
    }
    auto vector_json=[](const std::vector<int>& v) {
        std::cout<<"[";
        for (size_t i=0;i<v.size();++i) std::cout<<(i?",":"")<<v[i];
        std::cout<<"]";
    };
    std::cout<<"{\"h\":";vector_json(h);std::cout<<",\"tr\":";vector_json(tr);
    std::cout<<",\"st\":";vector_json(st);std::cout<<"}\n";
    enum Index {V,E,F,Beta,Tau,J,Covered,Shared,Horizontal,Layer,Next,Far,B0,B2,Bound};
    for (int i=2;i<argc;++i) {
        int d=std::stoi(argv[i]);
        Components components(size);
        for (int v=0;v<size;++v) if (dist[v]>=d) {
            if (dist[plus(v)]>=d) components.join(v,plus(v));
            if (s[v]<v && dist[s[v]]>=d) components.join(v,s[v]);
        }
        std::unordered_map<int,Signature> component;
        for (int v=0;v<size;++v) if (dist[v]>=d) {
            auto& a=component[components.find(v)];
            ++a[V];
            int degree=(dist[s[v]]>=d)+(dist[plus(v)]>=d)+(dist[minus(v)]>=d);
            a[E]+=degree;
            if (dist[v]==d) { ++a[Layer]; a[B0]+=degree==0; a[B2]+=degree==2; }
            else if (dist[v]==d+1) ++a[Next];
            else ++a[Far];
            // Sum incidences at every vertex. Divide edges by two and faces by six below.
            int incident=(face[v]>=d)+(face[s[v]]>=d);
            a[F]+=incident;
            bool horizontal=dist[v]==d+1 && dist[s[v]]==d+1;
            a[J]+=horizontal && incident>0;
            a[Covered]+=incident>0; a[Shared]+=incident==2;
            a[Horizontal]+=horizontal;
        }
        std::map<Signature,int> classes;
        for (auto& entry:component) {
            auto& a=entry.second;
            for (Index j : {E,J,Covered,Shared,Horizontal}) {
                check(a[j]%2==0);
                a[j]/=2;
            }
            check(a[F]%6==0);
            a[F]/=6;
            a[Beta]=a[E]-a[V]+1; a[Tau]=a[Beta]-a[F];
            a[Bound]=2*a[Tau]+a[Shared]-a[F]-2+a[B0]+a[J];
            ++classes[a];
        }
        std::cout<<"{\"d\":"<<d<<",\"classes\":[";
        bool comma=false;
        for (auto& entry:classes) {
            if (comma) std::cout<<',';
            comma=true;
            std::cout<<'['<<entry.second;
            for (int count:entry.first) std::cout<<','<<count;
            std::cout<<']';
        }
        std::cout<<"]}\n";
    }
}
