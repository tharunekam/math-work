// Verify an actual full apex unit or exclude the remaining binary top-closure candidates.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <vector>
constexpr int p=1000000007;
using Row=std::array<int,24>;
int powmod(int x,int n){int r=1;for(;n;n/=2,x=int(1LL*x*x%p))if(n%2)r=int(1LL*r*x%p);return r;}
int determinant(std::vector<Row> a,int h){
    int det=1;
    for(int j=0;j<h;++j){int k=j;while(k<h&&!a[k][j])++k;if(k==h)return 0;
        if(k!=j){std::swap(a[k],a[j]);det=-det;}int pivot=a[j][j],inv=powmod((p+pivot)%p,p-2);
        det=int(1LL*det*pivot%p);
        for(int i=j+1;i<h;++i)if(a[i][j]){
            int factor=int(1LL*a[i][j]*inv%p);
            for(int l=j+1;l<h;++l)a[i][l]=int((a[i][l]-1LL*factor*a[j][l])%p);
        }
    }return (p+det)%p;
}
bool apex(std::vector<int> const& tops,int a){
    std::vector<int> off;std::array<bool,512> cap{};
    for(int t:tops)if(t>>a&1)cap[t^(1<<a)]=true;else off.push_back(t);
    int h=off.size();if(h>24)return false;
    std::vector<Row> rows;std::vector<unsigned> masks,order;
    for(int r=0;r<512;++r)if(!cap[r] && std::popcount(unsigned(r))==4 && !(r>>a&1)){
        Row row{};unsigned mask=0;
        for(int j=0;j<h;++j)if((r&off[j])==r){
            mask|=1u<<j;row[j]=(std::popcount(unsigned(off[j]&((off[j]^r)-1)))%2)?-1:1;
        }if(mask){order.push_back(rows.size());rows.push_back(row);masks.push_back(mask);}
    }
    std::mt19937 rng(2039);
    for(int trial=0;trial<12;++trial){
        std::array<unsigned,24> pivots{};std::vector<Row> basis;
        for(unsigned i:order){unsigned x=masks[i];while(x){int j=std::countr_zero(x);
            if(!pivots[j]){pivots[j]=x;basis.push_back(rows[i]);break;}x^=pivots[j];}}
        if(int(basis.size())!=h)return false;
        int d=determinant(basis,h);
        // 5^(h/2) <= 5^12 < p/2. A unit residue is an exact signed unit.
        if(d==1||d==p-1)return true;
        std::shuffle(order.begin(),order.end(),rng);
    }
    return false;
}
int rank_top(std::vector<int> const &tops,int prime) {
    std::vector<std::array<int,126>> pivots(126);std::array<int,512> ids{};
    int next=0;for(unsigned r=0;r<512;++r)if(std::popcount(r)==4)ids[r]=next++;
    int rank=0;
    for(int t:tops){std::array<int,126> x{};int sign=1;for(unsigned b=t;b;b&=b-1){
        x[ids[t^(b&-b)]]=sign;sign=prime-sign;}
        for(int i=0;i<126;++i)if(x[i]){
            if(!pivots[i][i]){int inv=1;while(inv*x[i]%prime!=1)++inv;
                for(int j=i;j<126;++j)pivots[i][j]=x[j]*inv%prime;
                ++rank;break;}
            int fact=x[i];for(int j=i;j<126;++j)x[j]=(x[j]-fact*pivots[i][j]+prime*prime)%prime;
        }
    }return rank;
}
int main(){
    std::map<int,std::array<std::array<int,3>,40>> counts;int c,f;
    while(std::cin>>c>>f){if((c!=5&&c!=7&&c!=8&&c!=4311&&c!=432&&c!=6111&&c!=621&&c!=63)||f<31||f>39)return 2;
        std::vector<int> tops(f);for(int &t:tops)if(!(std::cin>>t))return 2;
        std::array<int,9> order{};std::array<int,9> off{};for(int a=0;a<9;++a){order[a]=a;for(int t:tops)if(!(t>>a&1))++off[a];}
        std::sort(order.begin(),order.end(),[&](int a,int b){return off[a]<off[b];});
        bool proved=false;for(int a:order)if(apex(tops,a)){proved=true;break;}
        if(proved){++counts[c][f][0];continue;}
        for(int mod:{3,5,7,11,13})if(rank_top(tops,mod)<f){proved=true;break;}
        if(proved){++counts[c][f][1];continue;}
        ++counts[c][f][2];std::cout<<c<<" "<<f;for(int t:tops)std::cout<<" "<<t;std::cout<<"\n";
    }
    for(int a:{5,7,8,4311,432,6111,621,63})for(int i=31;i<=39;++i)if(counts[a][i][0]+counts[a][i][1]+counts[a][i][2])
       std::cerr<<a<<" "<<i<<" "<<counts[a][i][0]<<" "<<counts[a][i][1]<<" "<<counts[a][i][2]<<"\n";
}
