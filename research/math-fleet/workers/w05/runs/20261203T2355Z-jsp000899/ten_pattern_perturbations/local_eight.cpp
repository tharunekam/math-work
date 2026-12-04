// Necessary exact local rank exclusion for a discovery search.
// For each eight-card, cubic minors annihilate every Boolean color assignment
// describing <=3 coincident clusters. If their coefficient ranks sum to56
// modulo1009, they sum to56 over Q as well, by exact orthogonality. Thus every
// cubic x_i*x_j*(x_i-x_j), which vanishes on the Boolean models, lies in the
// rational minor span. Such a card cannot have distinct nonzero color lengths.
// Failure of this test says only unresolved. It never certifies a realization.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int prime=1009, nc=6, nm=56;
using Cubic=array<int,nm>;using Lin=array<int,nc>;
int inv[prime],mon[nc][nc][nc];
vector<array<int,3>> monomials,triples;vector<Lin> forms;
map<Lin,int> linid;vector<Cubic> products;
int norm(int a){a%=prime;return a<0?a+prime:a;}
struct Basis{
    array<Cubic,nm> rows{};array<bool,nm> pivot{};int rank=0;
    bool insert(Cubic v){
        for(int&i:v)i=norm(i);
        for(int i=0;i<nm;++i)if(v[i]){
            if(!pivot[i]){pivot[i]=true;++rank;int c=inv[v[i]];
                for(int j=i;j<nm;++j)rows[i][j]=v[j]*c%prime;return true;}
            int c=v[i];for(int j=i;j<nm;++j)v[j]=norm(v[j]-c*rows[i][j]);
        }return false;
    }
    bool contains(Cubic v)const{
        for(int&i:v)i=norm(i);
        for(int i=0;i<nm;++i)if(v[i]){
            if(!pivot[i])return false;int c=v[i];
            for(int j=i;j<nm;++j)v[j]=norm(v[j]-c*rows[i][j]);
        }return true;
    }
};
int prod(int a,int b,int c){return(a*forms.size()+b)*forms.size()+c;}
int form(Lin f){auto[it,ok]=linid.emplace(f,forms.size());if(ok)forms.push_back(f);return it->second;}
void init(){
    inv[1]=1;for(int i=2;i<prime;++i)inv[i]=prime-(prime/i)*inv[prime%i]%prime;
    for(int i=0;i<nc;++i)for(int j=i;j<nc;++j)for(int k=j;k<nc;++k){
        array<int,3>s{i,j,k};int q=monomials.size();monomials.push_back(s);
        do{mon[s[0]][s[1]][s[2]]=q;}while(next_permutation(s.begin(),s.end()));
    }
    for(int i=0;i<nc;++i){Lin f{};f[i]=2;form(f);
        for(int j=0;j<nc;++j)for(int k=0;k<nc;++k){Lin g{};++g[i];++g[j];--g[k];form(g);}}
    int n=forms.size();products.resize(n*n*n);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k){
        auto&v=products[prod(i,j,k)];
        for(int p=0;p<nc;++p)if(forms[i][p])for(int q=0;q<nc;++q)if(forms[j][q])for(int r=0;r<nc;++r)if(forms[k][r])
            v[mon[p][q][r]]+=forms[i][p]*forms[j][q]*forms[k][r];
    }
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)triples.push_back({i,j,k});
}
using Gram=array<array<int,7>,7>;using Colors=array<array<int,10>,10>;
Cubic minor3(const Gram&g,int r,int c){
    const auto&a=triples[r];const auto&b=triples[c];Cubic z{};
    for(int turn=0;turn<3;++turn){
        auto&p=products[prod(g[a[0]][b[turn]],g[a[1]][b[(turn+1)%3]],g[a[2]][b[(turn+2)%3]])];
        auto&m=products[prod(g[a[0]][b[turn]],g[a[1]][b[(turn+2)%3]],g[a[2]][b[(turn+1)%3]])];
        for(int j=0;j<nm;++j)z[j]+=p[j]-m[j];
    }return z;
}
bool exclude(const Colors&C,const vector<int>&V){
    int used=0;for(int i=0;i<8;++i)for(int j=0;j<i;++j)used|=1<<C[V[i]][V[j]];
    int nused=__builtin_popcount(unsigned(used)),dimension=nused*(nused+1)*(nused+2)/6;
    Gram g{};for(int i=1;i<8;++i)for(int j=1;j<8;++j){
        Lin f{};++f[C[V[0]][V[i]]];++f[C[V[0]][V[j]]];if(i!=j)--f[C[V[i]][V[j]]];g[i-1][j-1]=linid.at(f);}
    Basis known,row;
    for(int mask=1;mask<64;++mask){
        if(mask&~used)continue;
        array<int,8>u{};int count=0;bool ok=true;
        for(int i=0;i<8&&ok;++i){
            int c=-1;for(int j=0;j<i;++j)if(!(mask>>C[V[i]][V[j]]&1)){c=u[j];break;}
            if(c<0){if(count==3){ok=false;break;}c=count++;}
            for(int j=0;j<i;++j)if((u[j]!=c)!=bool(mask>>C[V[i]][V[j]]&1)){ok=false;break;}u[i]=c;
        }
        if(ok){Cubic v{};for(int k=0;k<nm;++k){auto a=monomials[k];v[k]=((mask>>a[0])&(mask>>a[1])&(mask>>a[2]))&1;}known.insert(v);}
    }
    for(int r=0;r<35&&row.rank+known.rank<dimension;++r)for(int c=r;c<35&&row.rank+known.rank<dimension;++c)row.insert(minor3(g,r,c));
    return row.rank+known.rank==dimension;
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    init();ifstream in(argv[1]);ofstream out(argv[2]);string w;int source,edge,value;
    vector<pair<int,int>>es;for(int i=0;i<10;++i)for(int j=i+1;j<10;++j)es.push_back({i,j});
    long long total=0,excluded=0,cards=0,kept=0;
    while(in>>w>>source>>edge>>value){
        Colors C{};for(int t=0;t<45;++t){auto[a,b]=es[t];C[a][b]=C[b][a]=w[t]-'0';}
        auto[a,b]=es[edge];bool bad=false;
        for(int r=0;r<10&&!bad;++r)if(r!=a&&r!=b)for(int s=r+1;s<10&&!bad;++s)if(s!=a&&s!=b){
            vector<int>V;for(int i=0;i<10;++i)if(i!=r&&i!=s)V.push_back(i);++cards;bad=exclude(C,V);
        }
        ++total;if(bad)++excluded;else{++kept;out<<w<<' '<<source<<' '<<edge<<' '<<value<<'\n';}
        if(total%1000==0)cerr<<"processed="<<total<<" excluded="<<excluded<<" retained="<<kept<<" cards="<<cards<<'\n';
    }
    cerr<<"FINAL processed="<<total<<" excluded="<<excluded<<" retained="<<kept<<" cards="<<cards<<'\n';
}
