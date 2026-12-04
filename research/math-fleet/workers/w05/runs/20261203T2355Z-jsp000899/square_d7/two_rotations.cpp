// Reuse the previously frozen exact-rank and quadratic forms.
#define main previous_square_spectra_main
#include "three_spectra.cpp"
#undef main

bool impossible_rows(const vector<vector<int>>& a,int m){
    vector<vector<int>> independent;
    for(const auto& row:a){auto C=independent;C.push_back(row);auto b=C;vector<int> piv;
        if(rank_rref(b,piv)==(int)C.size())independent=C;}
    int r=independent.size();
    if(r<=4)return positive_impossible(independent,m);
    // Apply the rank-four sign test also to every four-row subset.
    for(int i=0;i<r;++i){auto b=independent;b.erase(b.begin()+i);if(positive_impossible(b,m))return true;}
    return false;
}
struct Rotation{int power,idx;vector<int> row;};
vector<Rotation> good(int m,int lo,const Spectrum& s,const vector<vector<int>>& b){
    vector<Rotation> out;auto [p,q,r,t]=s;
    for(int power:{1,2})for(int id=0;id<m;++id){vector<int> row(m);
        for(int j=0;j<m;++j)row[j]=power*((j<=p)+(j<=t)-(j<=lo))-(j<=id);
        auto a=b;a.push_back(row);if(!impossible_rows(a,m))out.push_back({power,id,row});
    }
    return out;
}
string two_screen(int m,int lo, const vector<vector<int>>& a,const array<Spectrum,2>& specs){
    auto b=a;vector<int> piv;int k=rank_rref(b,piv);
    vector<int> free;for(int i=0;i<m;++i)if(find(piv.begin(),piv.end(),i)==piv.end())free.push_back(i);
    int d=free.size();if(d==0)return "linear_empty";
    if(d>2)return "higher_dimension";
    vector<V>L(m);
    for(int j=0;j<d;++j){L[free[j]][j]=1;for(int i=0;i<k;++i)L[piv[i]][j]=residue(-b[i][free[j]]);}
    for(int j=1;j<m;++j)for(int i=0;i<d;++i)L[j][i]=residue(L[j][i]+L[j-1][i]);
    vector<array<V,4>> polys;
    for(auto [p,q,r,s]:specs){array<V,4> f{};for(int j=0;j<d;++j){
        f[0][j]=residue(L[s][j]-L[p][j]);f[1][j]=residue(L[r][j]-L[q][j]);f[2][j]=L[lo][j];f[3][j]=residue(L[p][j]+L[s][j]);}polys.push_back(f);}
    static const array<PolynomialSpace,3> spaces={PolynomialSpace(0),PolynomialSpace(1),PolynomialSpace(2)};
    return spaces[d].resultant(polys)?"nonzero_resultant":"remaining";
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    inverse[1]=1;for(int i=2;i<prime;++i)inverse[i]=prime-prime/i*inverse[prime%i]%prime;
    ofstream out(argv[1]);map<pair<int,string>,int> counts;
    for(int m=5;m<=7;++m){
        vector<Spectrum>S;
        for(int a=0;a<m;++a)for(int b=a+1;b<m;++b)for(int c=b+1;c<m;++c)for(int d=c+1;d<m;++d)S.push_back({a,b,c,d});
        for(int lo=0;lo<m;++lo)for(int hi=lo+1;hi<m;++hi)
        for(int i=0;i<(int)S.size();++i)for(int j=i+1;j<(int)S.size();++j){
            array<Spectrum,2> sp={S[i],S[j]};vector<vector<int>> base(3,vector<int>(m));int mask=(1<<lo)|(1<<hi);
            for(int k=0;k<m;++k){base[0][k]=(k<=hi)-2*(k<=lo);
                for(int h=0;h<2;++h){auto [a,b,c,d]=sp[h];base[h+1][k]=(k<=a)+(k<=d)-(k<=b)-(k<=c);}}
            for(auto z:sp)for(int k:z)mask|=1<<k;
            if(impossible_rows(base,m))continue;
            const auto r0=good(m,lo,sp[0],base),r1=good(m,lo,sp[1],base);
            for(const auto& u:r0)for(const auto& v:r1){
                if((mask|(1<<u.idx)|(1<<v.idx))!=(1<<m)-1)continue;
                auto a=base;a.push_back(u.row);a.push_back(v.row);
                auto type=two_screen(m,lo,a,sp);
                if((type=="remaining"||type=="higher_dimension") && impossible_rows(a,m))type="ordering";
                ++counts[{m,type}];
                if(type=="remaining"||type=="higher_dimension"){
                    out<<m<<" "<<lo<<" "<<hi;for(auto z:sp){out<<" ";for(int k:z)out<<k;}
                    out<<" "<<u.power<<":"<<u.idx<<" "<<v.power<<":"<<v.idx<<" "<<type<<"\n";}
            }
        }
    }
    for(auto&[k,v]:counts)cout<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
