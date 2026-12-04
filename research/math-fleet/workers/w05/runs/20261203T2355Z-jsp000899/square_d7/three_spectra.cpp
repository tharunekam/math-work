#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using namespace std;
using V=array<int,7>;
using Spectrum=array<int,4>;
constexpr int prime=1009;
int inverse[prime];

int residue(int a){ a%=prime; return a<0?a+prime:a; }
int determinant(const vector<vector<int>>& a){
    if(a.empty())return 1;
    if(a.size()==1)return a[0][0];
    if(a.size()==2)return a[0][0]*a[1][1]-a[0][1]*a[1][0];
    return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
          -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
          +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
}
int rank_rref(vector<vector<int>>& a, vector<int>& piv){
    int n=a[0].size(),k=0;
    for(auto& row:a)for(int& q:row)q=residue(q);
    for(int j=0;j<n && k<(int)a.size();++j){
        int r=k;while(r<(int)a.size()&&!a[r][j])++r;
        if(r==(int)a.size())continue;
        swap(a[k],a[r]);int v=inverse[a[k][j]];
        for(int& x:a[k])x=residue(x*v);
        for(int i=0;i<(int)a.size();++i)if(i!=k&&a[i][j]){
            int c=a[i][j];for(int h=j;h<n;++h)a[i][h]=residue(a[i][h]-c*a[k][h]);
        }
        piv.push_back(j);++k;
    }return k;
}
bool rank_full(vector<vector<int>> a){vector<int> piv;return rank_rref(a,piv)==(int)a[0].size();}

// A single signed row-space certificate rules out a vector of strictly positive gaps.
bool positive_impossible(const vector<vector<int>>& forms,int m){
    int n=forms.size();
    for(int mask=0;mask<(1<<m);++mask){
        if(__builtin_popcount((unsigned)mask)!=n-1)continue;
        vector<int> cols;for(int j=0;j<m;++j)if(mask>>j&1)cols.push_back(j);
        vector<int> c(n);
        for(int i=0;i<n;++i){
            vector<vector<int>> minor;
            for(int k=0;k<n;++k)if(i!=k){
                vector<int> row;for(int j:cols)row.push_back(forms[k][j]);minor.push_back(row);
            }
            c[i]=(i&1?-1:1)*determinant(minor);
        }
        bool pos=false,neg=false;
        for(int j=0;j<m;++j){int x=0;for(int i=0;i<n;++i)x+=c[i]*forms[i][j];pos|=x>0;neg|=x<0;}
        if(pos!=neg)return true;
    }return false;
}
struct PolynomialSpace{
    int d;vector<array<int,4>> quadratic,quartic;map<array<int,4>,int> qi;
    explicit PolynomialSpace(int n):d(n){
        for(int i=0;i<d;++i)for(int j=i;j<d;++j){array<int,4> v{};v[i]++;v[j]++;quadratic.push_back(v);}
        for(int i=0;i<d;++i)for(int j=i;j<d;++j)for(int k=j;k<d;++k)for(int l=k;l<d;++l){
            array<int,4> v{};for(int h:{i,j,k,l})v[h]++;qi[v]=quartic.size();quartic.push_back(v);}
    }
    bool resultant(const vector<array<V,4>>& polys)const{
        vector<vector<int>> mat;
        for(const auto& L:polys){
            vector<int> sq;
            for(int i=0;i<d;++i)for(int j=i;j<d;++j){
                // L0^2 + L1^2 +4 L2^2 −4 L2*L3.
                int z=(i==j?1:2)*(L[0][i]*L[0][j]+L[1][i]*L[1][j]+4*L[2][i]*L[2][j]);
                z-=4*L[2][i]*L[3][j];if(i!=j)z-=4*L[2][j]*L[3][i];sq.push_back(residue(z));}
            for(auto t:quadratic){vector<int> row(quartic.size());
                for(int j=0;j<(int)sq.size();++j){auto x=t;for(int k=0;k<d;++k)x[k]+=quadratic[j][k];row[qi.at(x)]=sq[j];}
                mat.push_back(row);}
        }return rank_full(mat);
    }
};
string criterion(int m,int lo,int hi,const array<Spectrum,3>& specs){
    vector<vector<int>> a(4,vector<int>(m));
    for(int j=0;j<m;++j)a[0][j]=(j<=hi)-2*(j<=lo);
    for(int i=0;i<3;++i){auto [p,q,r,s]=specs[i];
        for(int j=0;j<m;++j)a[i+1][j]=(j<=p)+(j<=s)-(j<=q)-(j<=r);}
    auto b=a;vector<int> piv;int k=rank_rref(b,piv);
    if(k==4 && positive_impossible(a,m))return "ordering";
    if(k<4){
        vector<vector<int>> independent;
        for(auto row:a){auto t=independent;t.push_back(row);auto r=t;vector<int> pi;
            if(rank_rref(r,pi)==(int)t.size())independent=t;}
        if(positive_impossible(independent,m))return "ordering";
    }
    vector<int> free;for(int j=0;j<m;++j)if(find(piv.begin(),piv.end(),j)==piv.end())free.push_back(j);
    int d=free.size();if(d>3)return "higher_dimension";
    vector<V> L(m);
    for(int j=0;j<d;++j){
        L[free[j]][j]=1;
        for(int i=0;i<k;++i)L[piv[i]][j]=residue(-b[i][free[j]]);
    }
    for(int j=1;j<m;++j)for(int i=0;i<d;++i)L[j][i]=residue(L[j][i]+L[j-1][i]);
    vector<array<V,4>> polys;
    for(auto [p,q,r,s]:specs){array<V,4> f{};
        for(int j=0;j<d;++j){f[0][j]=residue(L[s][j]-L[p][j]);f[1][j]=residue(L[r][j]-L[q][j]);
              f[2][j]=L[lo][j];f[3][j]=residue(L[p][j]+L[s][j]);}polys.push_back(f);}
    static const array<PolynomialSpace,4> spaces={PolynomialSpace(0),PolynomialSpace(1),PolynomialSpace(2),PolynomialSpace(3)};
    if(spaces[d].resultant(polys))return "nonzero_resultant";
    return "remaining";
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    inverse[1]=1;for(int i=2;i<prime;++i)inverse[i]=prime-prime/i*inverse[prime%i]%prime;
    ofstream out(argv[1]);map<pair<int,string>,int> counts;
    for(int m=5;m<=7;++m){
        vector<Spectrum> specs;for(int a=0;a<m;++a)for(int b=a+1;b<m;++b)for(int c=b+1;c<m;++c)for(int d=c+1;d<m;++d)specs.push_back({a,b,c,d});
        for(int lo=0;lo<m;++lo)for(int hi=lo+1;hi<m;++hi)
        for(int i=0;i<(int)specs.size();++i)for(int j=i+1;j<(int)specs.size();++j)for(int k=j+1;k<(int)specs.size();++k){
            array<Spectrum,3> s={specs[i],specs[j],specs[k]};int mask=(1<<lo)|(1<<hi);
            for(auto t:s)for(int q:t)mask|=1<<q;if(mask!=(1<<m)-1)continue;
            string type=criterion(m,lo,hi,s);++counts[{m,type}];
            if(type=="remaining"||type=="higher_dimension"){out<<m<<" "<<lo<<" "<<hi;
                for(auto t:s){out<<" ";for(int q:t)out<<q;}out<<" "<<type<<"\n";}
        }
    }
    for(auto& [k,v]:counts)cout<<k.first<<" "<<k.second<<" "<<v<<"\n";
    return 0;
}
