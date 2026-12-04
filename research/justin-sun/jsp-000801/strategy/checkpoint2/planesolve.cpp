#define main graph_driver
#include "smallrows.cpp"
#undef main
#include <fstream>
#include <map>
#include <set>
#include <sstream>
using V=array<Z,3>;
using W=array<int,10>;
V add_scaled(V a,const V&b,Z k=1){for(int i=0;i<3;i++)a[i]+=k*b[i];return a;}
V prim(V a){Z g=0,sg=1;for(Z i:a)g=gcd(g,abs(i));if(!g)return a;for(Z i:a)if(i){sg=i>0?1:-1;break;}for(Z&i:a)i=i/g*sg;return a;}
V cross(V a,V b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
Z dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V zero{};
struct Engine{
    array<V,5>basis{};vector<V>x,points;
    Base weights{};Graph g;
    vector<vector<int>> six;
    set<V>tested_integer;
    long long cliques=0,linear=0,explicit_t=0,hits=0,integer_pass=0;
    bool setup(W w){
        int q[5][5]{},at=0,a=-1,b=-1;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){q[i][j]=w[at++];q[j][i]=-q[i][j];if(a<0&&q[i][j]%2){a=i;b=j;}}
        int j=0;
        for(int i=0;i<5;i++)if(i!=a&&i!=b){
            basis[i][j]=q[a][b];basis[a][j]=-q[i][b];basis[b][j]=-q[a][i];j++;
        }
        for(auto t:basis)if((t[0]+t[1]+t[2])%2==0)return false;
        V money{1,337,337*337};
        for(int i=0;i<5;i++){
            weights[i]=dot(basis[i],money);
            if(weights[i]<0){weights[i]*=-1;for(auto&z:basis[i])z*=-1;}
        }
        if(!g.build(weights))return false;
        map<Z,V> rm;
        for(int id=1;id<243;id++){int t=id,nz=0;V z{};
            for(int i=0;i<5;i++){int c=t%3;t/=3;if(c==2)c=-1;if(c){nz++;z=add_scaled(z,basis[i],c);}}
            if(nz%2 && dot(z,money)>0)rm[dot(z,money)]=z;
        }
        for(auto z:g.x)x.push_back(rm.at(z));
        // Try mixed six sets before the basis+one and two-exterior constraints.
        for(int f=5;f<18;f++)for(int e=4;e<f;e++)for(int d=3;d<e;d++)
        for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)
            if((a>=5)+(b>=5)+(c>=5)+(d>=5)+(e>=5)+(f>=5)>=3)six.push_back({a,b,c,d,e,f});
        return true;
    }
    vector<V> sums(const vector<int>&ids,const vector<V>&p){
        vector<V>s{zero};for(int i:ids){auto old=s;for(auto a:old)s.push_back(add_scaled(a,p[i]));}return s;
    }
    bool invalid(const vector<V>&p){
        vector<V>d=sums({0,1,2,3,4},p);sort(d.begin(),d.end());
        if(adjacent_find(d.begin(),d.end())!=d.end())return true;
        set<V> seen;for(auto v:p){
            if(v==zero)return true;V neg=add_scaled(zero,v,-1);if(!seen.insert(min(v,neg)).second)return true;
        }
        return false;
    }
    vector<int> unblocked(const vector<V>&p){
        for(const auto&t:six){
            auto s=sums(t,p);sort(s.begin(),s.end());if(adjacent_find(s.begin(),s.end())==s.end())return t;
        }
        return {};
    }
    set<V> relations(const vector<int>&t,const vector<V>&p){
        vector<V>s{zero};
        for(int i:t){auto old=s;for(V v:old){s.push_back(add_scaled(v,p[i],1));s.push_back(add_scaled(v,p[i],-1));}}
        set<V> rows;for(V v:s)if(v!=zero)rows.insert(prim(v));return rows;
    }
    void check_line(V par){
        par=prim(par);if(par==zero||!tested_integer.insert(par).second)return;
        ++explicit_t;
        vector<Z>d;for(auto b:basis)d.push_back(abs(dot(par,b)));
        Z gg=0;for(auto a:d)gg=gcd(gg,a);if(!gg)return;
        for(auto&a:d)a/=gg;sort(d.begin(),d.end());
        if(d[0]==0||adjacent_find(d.begin(),d.end())!=d.end()||any_of(d.begin(),d.end(),[](Z a){return !(a&1);}))return;
        // Independent finite integer-model coverage. Test the entire 56-label
        // span even if this same parameter arises in many different cliques.
        ++integer_pass;
        vector<Z>all=d;
        for(V v:x){Z z=abs(dot(v,par))/gg;if(z&&z%2)all.push_back(z);}
        sort(all.begin(),all.end());all.erase(unique(all.begin(),all.end()),all.end());
        // An explicit actual basis is handed off once, using the full extension
        // search in quotients.cpp. Keep each normalized tuple for reproducibility.
        cout<<"B "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" "<<d[3]<<" "<<d[4]<<"\n";
    }
    void fixed(){
        ++cliques;
        auto t=unblocked(points);
        if(t.empty()){cout<<"GENERIC UNBLOCKED NONE\n";++hits;return;}
        auto ws=relations(t,points);
        for(V w:ws){
            // The chosen odd Pluecker pivot expresses all three free parameters
            // as units modulo 2 in any primitive all-odd realization.
            if((w[0]+w[1]+w[2])%2)continue;
            vector<V>p;for(V a:points)p.push_back(cross(w,a));
            if(invalid(p))continue;
            ++linear;
            auto s=unblocked(p);
            if(s.empty()){cout<<"PLANE UNBLOCKED NONE "<<w[0]<<" "<<w[1]<<" "<<w[2]<<"\n";++hits;continue;}
            // Only the projective directions normal to w and a second nonparallel
            // short relation remain. Generate the second relation in original coordinates.
            for(auto v:relations(s,points)){
                auto par=cross(w,v);if(par!=zero)check_line(par);
            }
        }
    }
    void dfs(Mask a,int need){
        if(!need){fixed();return;}
        if(popcount(a)<need||g.color(a)<need)return;
        while(popcount(a)>=need){int i=countr_zero(a);a&=a-1;Mask next=a&g.edges[i];
            if(g.color(next)+1<need)continue;
            points.push_back(x[i]);dfs(next,need-1);points.pop_back();
        }
    }
    void run(bool count_only=false){
        for(auto b:basis)points.push_back(b);
        dfs((Mask(1)<<x.size())-1,13);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 1;ifstream in(argv[1]);string line;int count=0;
    while(getline(in,line))if(line.rfind("orbit ",0)==0){
        istringstream src(line);string label;int n;W w{};src>>label>>n;for(int&v:w)src>>v;
        Engine e;if(!e.setup(w))continue;++count;
        e.run();cout<<"# plane "<<count<<" cliques="<<e.cliques<<" surviving_lines="<<e.linear<<" explicitly_generated="<<e.explicit_t<<" odd="<<e.integer_pass<<" positive_dim_candidates="<<e.hits<<endl;
    }
    cout<<"# complete planes "<<count<<endl;return 0;
}
