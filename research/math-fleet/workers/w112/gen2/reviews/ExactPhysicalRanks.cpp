#include <cstdint>
#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Z=__int128_t;
using M=std::vector<std::vector<Z>>;
using W=uint64_t;
std::pair<int,Z> exact(M m) {
    int n=m.size(), cols=n?m[0].size():0, r=0,sign=1;
    Z prev=1;
    for(int j=0;j<cols&&r<n;j++){
        int nonzero=r;
        while(nonzero<n&&!m[nonzero][j])++nonzero;
        if(nonzero==n)continue;
        if(nonzero!=r){std::swap(m[nonzero],m[r]);sign=-sign;}
        Z pivot=m[r][j];
        for(int i=r+1;i<n;i++){
            for(int h=j+1;h<cols;h++){
                Z a,b,x;
                if(__builtin_mul_overflow(pivot,m[i][h],&a)||__builtin_mul_overflow(m[i][j],m[r][h],&b)||__builtin_sub_overflow(a,b,&x))throw 5;
                if(x%prev!=0)throw 1;
                m[i][h]=x/prev;
            }
            m[i][j]=0;
        }
        prev=pivot;++r;
    }
    return {r,sign*prev};
}
int main(){
 int k,L,m,classes=0,pos=0,neg=0;
 while(std::cin>>k>>L>>m){
    std::vector<int> nonfaces(m);for(int&f:nonfaces)std::cin>>f;
    int r;std::cin>>r;std::vector<W> selrow(r),selcol(r);
    for(W& x:selrow)std::cin>>x;for(W& x:selcol)std::cin>>x;
    std::set<W> rr,cc;
    for(int i=0;i<k+2;i++){
        W facet=0;
        for(int w=0;w<m;w++)if(!(nonfaces[w]&(1<<i)))facet|=(W(1)<<w);
        for(W x=facet;x;x=(x-1)&facet){
            if(__builtin_popcountll(x)==k-1)cc.insert(x);
            if(__builtin_popcountll(x)==k-2)rr.insert(x);
        }
    }
    if(!std::all_of(selrow.begin(),selrow.end(),[&](W x){return rr.count(x);})||
       !std::all_of(selcol.begin(),selcol.end(),[&](W x){return cc.count(x);}))throw 2;
    auto matrix=[](const std::vector<W>& rows,const std::vector<W>& cols){
        M a(rows.size(),std::vector<Z>(cols.size()));
        for(size_t j=0;j<cols.size();j++)for(size_t i=0;i<rows.size();i++){
            W diff=cols[j]^rows[i];
            if((cols[j]&rows[i])==rows[i]&&__builtin_popcountll(diff)==1)
                a[i][j]=__builtin_parityll(cols[j]&(diff-1))?-1:1;
        }return a;
    };
    auto sub=exact(matrix(selrow,selcol));
    if(sub.first!=r||(sub.second!=1&&sub.second!=-1))throw 3;
    auto rank=exact(matrix(std::vector<W>(rr.begin(),rr.end()),std::vector<W>(cc.begin(),cc.end()))).first;
    if(rank!=r)throw 4;
    classes++; if(sub.second==1)pos++;else neg++;
 }
 std::cout<<"exact_rank_and_determinant "<<classes<<" positive "<<pos<<" negative "<<neg<<"\n";
}
