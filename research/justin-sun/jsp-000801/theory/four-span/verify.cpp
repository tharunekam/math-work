// Replay the four-generator exclusion by recursively intersecting rational
// parameter spaces. Each space is stored as a basis in ambient coordinates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
using Vec = std::array<Integer,4>;
using Space = std::vector<Vec>;
using Key = std::array<Integer,6>;
using Six = std::array<int,6>;

template <size_t N>
std::array<Integer,N> primitive(std::array<Integer,N> v) {
    Integer g = 0;
    for (auto z : v) g=std::gcd(g,z);
    if (g==0) return v;
    auto first=std::find_if(v.begin(),v.end(),[](Integer x){return x!=0;});
    if (*first<0) g=-g;
    for (auto &z:v) z/=g;
    return v;
}
Integer dot(const Vec &a,const Vec &b) {
    return std::inner_product(a.begin(),a.end(),b.begin(),Integer{0});
}
Vec combine(const Vec &a,Integer c,const Vec &b,Integer d) {
    Vec v{};
    for(int i=0;i<4;i++) v[i]=c*a[i]+d*b[i];
    return v;
}
Integer det3(const Vec &a,const Vec &b,const Vec &c,int i,int j,int k) {
    return a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])
         +a[k]*(b[i]*c[j]-b[j]*c[i]);
}
Key key(const Space &s) {
    Key k{};
    if(s.size()==1) std::copy(s[0].begin(),s[0].end(),k.begin());
    if(s.size()==2) {
        int p=0;
        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++)
            k[p++]=s[0][i]*s[1][j]-s[0][j]*s[1][i];
    }
    if(s.size()==3) {
        k[0]=det3(s[0],s[1],s[2],1,2,3);
        k[1]=-det3(s[0],s[1],s[2],0,2,3);
        k[2]=det3(s[0],s[1],s[2],0,1,3);
        k[3]=-det3(s[0],s[1],s[2],0,1,2);
    }
    return primitive(k);
}
bool vanishes(const Vec &v,const Space &s) {
    return std::all_of(s.begin(),s.end(),[&](const Vec &b){return dot(v,b)==0;});
}
Space restrict_to(const Space &s,const Vec &h) {
    int i=0;
    while(i<int(s.size()) && dot(h,s[i])==0) ++i;
    if(i==int(s.size())) throw std::logic_error("zero normal");
    Space child;
    for(int j=0;j<int(s.size());j++) if(i!=j)
        child.push_back(primitive(combine(s[j],dot(h,s[i]),s[i],-dot(h,s[j]))));
    return child;
}
std::vector<Vec> ternary4() {
    std::set<Vec> u;
    for(int code=1;code<81;code++){
        int x=code;Vec v{};
        for(auto &z:v){z=x%3==2?-1:x%3;x/=3;}
        u.insert(primitive(v));
    }
    return {u.begin(),u.end()};
}
struct Sextuple {
    Six indices;
    std::vector<Vec> relations;
    bool initialized=false;
};
class Checker {
    std::vector<Vec> points, guards;
    std::vector<Sextuple> tuples;
    std::array<std::set<Key>,5> visited;
    std::array<Integer,5> terminal{};
    Integer bad=0,even=0,internal=0;
    void build_relations(Sextuple &t) {
        if(t.initialized) return;
        for(int code=1;code<729;code++){
            int x=code,terms=0,first=0;Vec v{};
            for(int j:t.indices){
                int c=x%3; x/=3;
                if(c==0) continue;
                int sg=c==1?1:-1;
                if(!first) first=sg;
                terms++;
                v=combine(v,1,points[j],sg);
            }
            if(first>0 && terms%2==0) t.relations.push_back(primitive(v));
        }
        std::sort(t.relations.begin(),t.relations.end());
        t.relations.erase(std::unique(t.relations.begin(),t.relations.end()),t.relations.end());
        t.initialized=true;
    }
    bool prove(const Space &s) {
        auto k=key(s);
        if(!visited[s.size()].insert(k).second) return true;
        if(s.size()==1 && std::any_of(k.begin(),k.begin()+4,[](Integer a){return a%2==0;})){
            even++;return true;
        }
        // For a codimension-one hyperplane its primitive normal must have even sum.
        if(s.size()==3 && std::accumulate(k.begin(),k.end(),Integer{0})%2!=0) {
            even++;return true;
        }
        if(std::any_of(guards.begin(),guards.end(),[&](const Vec &v){return vanishes(v,s);})){
            bad++;return true;
        }
        for(auto &t:tuples){
            build_relations(t);
            if(std::any_of(t.relations.begin(),t.relations.end(),[&](const Vec &v){return vanishes(v,s);}))continue;
            if(s.size()==1){terminal[1]++;return true;}
            internal++;
            for(const Vec &h:t.relations){
                if(std::accumulate(h.begin(),h.end(),Integer{0})%2!=0) continue;
                if(!prove(restrict_to(s,h)))return false;
            }
            return true;
        }
        std::cout<<"unresolved subspace dimension "<<s.size()<<" basis";
        for(auto v:s) for(auto a:v) std::cout<<" "<<a;
        std::cout<<"\n";return false;
    }
public:
    Checker(const std::vector<Vec> &forms,const std::vector<int> &missing) {
        for(int i=0;i<int(forms.size());i++) if(std::find(missing.begin(),missing.end(),i)==missing.end()) points.push_back(forms[i]);
        auto baseline=ternary4();std::set<Vec> blocked(baseline.begin(),baseline.end());
        for(int i=0;i<int(points.size());i++) for(int j=0;j<i;j++) for(int sg:{-1,1})
            blocked.insert(primitive(combine(points[i],1,points[j],sg)));
        guards={blocked.begin(),blocked.end()};
        int n=points.size();
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)
        for(int d=0;d<c;d++)for(int e=0;e<d;e++)for(int f=0;f<e;f++)
            tuples.push_back({{a,b,c,d,e,f},{},false});
        std::mt19937 rng(401);std::shuffle(tuples.begin(),tuples.end(),rng);
    }
    bool run() {
        Space s;for(int j=0;j<4;j++){Vec v{};v[j]=1;s.push_back(v);}
        bool ok=prove(s);
        std::cout<<" ok="<<ok<<" subspaces=";
        for(int r=1;r<=4;r++) std::cout<<visited[r].size()<<",";
        std::cout<<" direct_six="<<terminal[1]<<" guards="<<bad<<" parity="<<even<<" splits="<<internal<<"\n"<<std::flush;
        return ok;
    }
};
int main(int argc,char **argv) {
    if(argc<2) return 2;
    int m=std::stoi(argv[1]);
    std::vector<Vec> forms;
    for(int j=0;j<4;j++){Vec v{};v[j]=1;forms.push_back(v);}
    for(auto v:ternary4()) if(std::count(v.begin(),v.end(),Integer{0})==1) forms.push_back(v);
    std::set<std::vector<int>> remaining;
    for(int mask=0;mask<(1<<16);mask++) if(__builtin_popcount(unsigned(mask))==m){
        std::vector<int> h;for(int j=0;j<16;j++) if((mask>>j)&1)h.push_back(4+j);
        remaining.insert(h);
    }
    int covered=0;
    while(!remaining.empty()){
        auto h=*remaining.begin();std::array<int,4> p{0,1,2,3};
        int orbit=0;
        do{
            for(int signs=0;signs<16;signs++){
                std::vector<int> im;for(int i:h){
                    Vec v{};for(int j=0;j<4;j++) v[j]=((signs>>j)&1?-1:1)*forms[i][p[j]];
                    v=primitive(v);
                    im.push_back(int(std::find(forms.begin(),forms.end(),v)-forms.begin()));
                }
                std::sort(im.begin(),im.end());orbit+=remaining.erase(im);
            }
        }while(std::next_permutation(p.begin(),p.end()));
        covered+=orbit;std::cout<<"missing=";for(auto i:h)std::cout<<i<<",";
        std::cout<<" orbit="<<orbit<<std::flush;Checker check(forms,h);
        if(!check.run())return 1;
    }
    std::cout<<"all_missing_patterns="<<covered<<"\n";
}
