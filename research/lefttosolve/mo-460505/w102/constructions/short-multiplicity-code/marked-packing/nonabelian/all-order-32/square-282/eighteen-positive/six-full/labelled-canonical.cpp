// Canonical labelled projective configurations of rank seven over F_3.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using Key = array<int,19>;
using Matrix = array<array<int,18>,7>;
struct ParityForest {
    array<int,25> par{}, sig{};
    ParityForest(){for(int i=0;i<25;i++)par[i]=i;}
    int root(int i){
        if(par[i]==i)return i;
        int p=par[i];par[i]=root(p);sig[i]^=sig[p];return par[i];
    }
    void imposeTreeEdge(int i,int j,int parity){
        int a=root(i),b=root(j);
        if(a!=b){par[b]=a;sig[b]=sig[i]^sig[j]^parity;}
    }
    int phase(int i){root(i);return sig[i];}
};
Key normalize(int layout,const array<int,18>& x,int& maximumRank){
    Matrix m{};
    for(int j=0;j<18;j++){
        int code=x[j];
        if(code<=0||code>=2187)throw runtime_error("ray outside seven coordinates");
        for(int i=0;i<7;i++){m[i][j]=code%3;code/=3;}
    }
    int rank=0;maximumRank=0;
    for(int j=0;j<18&&rank<7;j++){
        int k=rank;while(k<7&&!m[k][j])k++;
        if(k==7)continue;
        if(j<5)maximumRank++;
        swap(m[k],m[rank]);int z=m[rank][j];
        if(z==2)for(int s=0;s<18;s++)m[rank][s]=(3-m[rank][s])%3;
        for(int i=0;i<7;i++)if(i!=rank&&m[i][j]){
            int q=m[i][j];for(int s=0;s<18;s++)m[i][s]=(6+m[i][s]-q*m[rank][s])%3;
        }
        rank++;
    }
    if(rank!=7)throw runtime_error("rank violation");
    ParityForest forest;
    for(int i=0;i<7;i++)for(int j=0;j<18;j++)if(m[i][j])
        forest.imposeTreeEdge(i,7+j,m[i][j]==2);
    Key key{};key[0]=layout;
    for(int j=0;j<18;j++){
        int acc=0;
        for(int i=6;i>=0;i--){
            int a=m[i][j];if(a&&(forest.phase(i)^forest.phase(7+j)))a=3-a;
            acc=3*acc+a;
        }
        key[j+1]=acc;
    }
    return key;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream input(argv[1]);ofstream out(argv[2]);if(!input||!out)return 3;
    map<Key,int> classes;
    map<int,int> rankRaw;int layout,word,d,total=0;
    while(input>>layout>>word>>d){
        if(d!=7)throw runtime_error("unexpected rank-eight survivor");
        array<int,18>x{};for(auto&v:x)if(!(input>>v))return 4;
        int rank;auto k=normalize(layout,x,rank);classes[k]++;rankRaw[rank]++;total++;
        if(total%200000==0)cerr<<"examined "<<total<<" ordered images\n";
    }
    if(!input.eof())return 5;
    map<int,int> rankOrbits,sizeHistogram;
    for(const auto&[key,multiplicity]:classes){
        array<int,18>x{};for(int j=0;j<18;j++)x[j]=key[j+1];
        int rank;auto check=normalize(key[0],x,rank);
        if(check!=key)throw runtime_error("normal form is not idempotent");
        rankOrbits[rank]++;sizeHistogram[multiplicity]++;
        out<<multiplicity;for(auto v:key)out<<' '<<v;out<<'\n';
    }
    cout<<"images "<<total<<" distinct "<<classes.size()<<"\n";
    for(auto [r,n]:rankRaw)cout<<"maximum-rank "<<r<<" raw "<<n<<" distinct "<<rankOrbits[r]<<"\n";
    for(auto [s,n]:sizeHistogram)cout<<"multiplicity "<<s<<" classes "<<n<<"\n";
}
