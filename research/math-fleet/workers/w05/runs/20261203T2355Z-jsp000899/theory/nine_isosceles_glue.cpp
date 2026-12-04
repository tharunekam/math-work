#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Word=array<int,9>;
int hist(const Word&w,bool columns){
    int x=0;
    for(int i=0;i<3;++i)for(int j=0;j<3;++j)x+=1<<(8*i+2*w[columns?3*j+i:3*i+j]);
    return x;
}
bool compatible(int a,int b){
    for(int k=0;k<12;++k){int v=((a>>(2*k))&3)+((b>>(2*k))&3);if(v<1||v>2)return false;}
    return true;
}
struct Option{Word w;int r,c;};
using Matrix=array<array<int,9>,9>;
bool local(const Word&ab,const Word&ac,const Word&bc){
    Matrix t{};
    for(int k:{0,3,6}){t[k][k+1]=t[k+1][k]=4;t[k][k+2]=t[k+2][k]=t[k+1][k+2]=t[k+2][k+1]=5;}
    for(int i=0;i<3;++i)for(int j=0;j<3;++j){
        t[i][3+j]=t[3+j][i]=ab[3*i+j];t[i][6+j]=t[6+j][i]=ac[3*i+j];t[i+3][j+6]=t[j+6][i+3]=bc[3*i+j];
    }
    for(int i=0;i<9;++i)for(int j=0;j<i;++j){
        int n=0;for(int k=0;k<9;++k)if(k!=i&&k!=j&&t[i][k]==t[j][k])++n;
        if(n>2)return false;
    }return true;
}
int main(int argc,char**argv){
    ifstream in(argv[1]);ofstream out(argv[2]);vector<Word> roots;set<Word> all;string s;
    while(in>>s){
        Word w;for(int i=0;i<9;++i)w[i]=s[i]-'0';roots.push_back(w);
        for(int tr:{0,1})for(int flip:{0,1}){
            int idx[3]={flip,1-flip,2};array<int,4> p{0,1,2,3};
            do{Word x;for(int i=0;i<3;++i)for(int j=0;j<3;++j)x[3*i+j]=p[w[tr?3*idx[j]+idx[i]:3*idx[i]+idx[j]]];all.insert(x);}
            while(next_permutation(p.begin(),p.end()));
        }
    }
    vector<Option> opts;for (auto w:all)opts.push_back({w,hist(w,false),hist(w,true)});
    long long stage1=0,stage2=0;
    for(auto a:roots){
        int ar=hist(a,false),ac=hist(a,true);vector<int> un,vn;
        for(int i=0;i<(int)opts.size();++i){if(compatible(ar,opts[i].r))un.push_back(i);if(compatible(ac,opts[i].r))vn.push_back(i);}
        for(int u:un)for(int v:vn){
            if(!compatible(opts[u].c,opts[v].c))continue;++stage1;
            if(!local(a,opts[u].w,opts[v].w))continue;++stage2;
            for(int n:a)out<<n;for(int n:opts[u].w)out<<n;for(int n:opts[v].w)out<<n;out<<'\n';
        }
    }
    cout<<roots.size()<<" "<<all.size()<<" "<<stage1<<" "<<stage2<<"\n";
}
