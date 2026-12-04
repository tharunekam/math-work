#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
const int prime=1009;
using Cubic=array<int,35>;using Lin=array<int,5>;
int inv[prime],mon[5][5][5];vector<array<int,3>> monomials,triples;vector<Lin> forms;map<Lin,int> linid;vector<Cubic> products;
int normalized(int a){a%=prime;return a<0?a+prime:a;}
struct Basis{
    array<Cubic,35> rows{};array<bool,35> pivot{};int rank=0;
    bool insert(Cubic v){
        for(int i=0;i<35;++i)v[i]=normalized(v[i]);
        for(int i=0;i<35;++i)if(v[i]){
            if(!pivot[i]){
                pivot[i]=true;++rank;int c=inv[v[i]];
                for(int j=i;j<35;++j)rows[i][j]=v[j]*c%prime;
                return true;
            }
            int c=v[i];for(int j=i;j<35;++j)v[j]=normalized(v[j]-c*rows[i][j]);
        }
        return false;
    }
};
int idproduct(int a,int b,int c){return (a*forms.size()+b)*forms.size()+c;}
int newform(Lin f){auto [it,ok]=linid.emplace(f,forms.size());if(ok)forms.push_back(f);return it->second;}
void init(){
    inv[1]=1;for(int i=2;i<prime;++i)inv[i]=prime-(prime/i)*inv[prime%i]%prime;
    for(int i=0;i<5;++i)for(int j=i;j<5;++j)for(int k=j;k<5;++k){
        array<int,3> s{i,j,k};int q=monomials.size();monomials.push_back(s);
        do{mon[s[0]][s[1]][s[2]]=q;}while(next_permutation(s.begin(),s.end()));
    }
    for(int i=0;i<5;++i){
        Lin f{};f[i]=2;newform(f);
        for(int j=0;j<5;++j)for(int k=0;k<5;++k){Lin g{};++g[i];++g[j];--g[k];newform(g);}
    }
    int n=forms.size();products.resize(n*n*n);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k){
        Cubic &v=products[idproduct(i,j,k)];
        for(int p=0;p<5;++p)if(forms[i][p])for(int q=0;q<5;++q)if(forms[j][q])for(int r=0;r<5;++r)if(forms[k][r])
            v[mon[p][q][r]]+=forms[i][p]*forms[j][q]*forms[k][r];
    }
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)triples.push_back({i,j,k});
}
using Gmat=array<array<int,7>,7>;
Cubic minor3(const Gmat& g,int r,int c){
    const auto a=triples[r],b=triples[c];
    Cubic z{};
    for(int turn=0;turn<3;++turn){
        const auto& plus=products[idproduct(g[a[0]][b[turn]],g[a[1]][b[(turn+1)%3]],g[a[2]][b[(turn+2)%3]])];
        const auto& minus=products[idproduct(g[a[0]][b[turn]],g[a[1]][b[(turn+2)%3]],g[a[2]][b[(turn+1)%3]])];
        for(int j=0;j<35;++j)z[j]+=plus[j]-minus[j];
    }
    return z;
}
struct Word{
    array<array<int,8>,8> colors{};Gmat gram{};
    Word(const string&s){
        int q=0;for(int i=0;i<8;++i)for(int j=i+1;j<8;++j)colors[i][j]=colors[j][i]=s[q++]-'0';
        for(int i=1;i<8;++i)for(int j=1;j<8;++j){
            Lin f{};++f[colors[0][i]];++f[colors[0][j]];if(i!=j)--f[colors[i][j]];
            gram[i-1][j-1]=linid.at(f);
        }
    }
    vector<int> partitions() const{
        vector<int> result;
        // Label mask specifies squared distances 0 (same cluster) or 1.
        for(int mask=1;mask<31;++mask){
            array<int,8> u{};int count=0;bool ok=true;
            for(int i=0;i<8 && ok;++i){
                int c=-1;for(int j=0;j<i;++j)if(!(mask>>colors[i][j]&1)){c=u[j];break;}
                if(c<0){if(count==3){ok=false;break;}c=count++;}
                for(int j=0;j<i;++j)if((u[j]!=c)!=bool(mask>>colors[i][j]&1)){ok=false;break;}
                u[i]=c;
            }
            if(ok && count>=2)result.push_back(mask);
        }
        return result;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;init();ifstream in(argv[1]);ofstream out(argv[2]);string s;int multiplicity;
    while(in>>s>>multiplicity){
        Word w(s);Basis known,row;auto masks=w.partitions();
        for(int m:masks){
            Cubic u{};for(int k=0;k<35;++k){auto v=monomials[k];u[k]=((m>>v[0])&(m>>v[1])&(m>>v[2]))&1;}known.insert(u);
        }
        vector<int> pivots;
        for(int i=0;i<35 && row.rank+known.rank<35;++i)for(int j=i;j<35 && row.rank+known.rank<35;++j)
            if(row.insert(minor3(w.gram,i,j)))pivots.push_back(i*35+j);
        out<<s<<" "<<row.rank<<" "<<known.rank<<" ";for(int a:pivots)out<<a<<",";out<<"\n";
    }
}
