// C++17 directed exhaustive low-prefix sieve for fixed exceptional orders.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
constexpr int precision=69, cutoff=54, limit=13333335;
constexpr W Q=W(1)<<precision, H=W(1)<<cutoff;
constexpr U factorial[]={1,1,2,6,24,120,720,5040,40320,362880,3628800};
struct Row { W center; U mask, first,second; int shift; };
W ceiling(W a,W b){return (a+b-1)/b;}
std::pair<U,U> low_coefficients(U target){
    std::array<U,12> moments; moments.fill(1);
    U first=0,second=0;
    for(int e=1;e<=cutoff;e++){
        if(!((target-moments[1])&(U(1)<<e)))continue;
        second+=first>>e;
        first+=U(H)>>e;
        for(int d=1;d<11;d++)moments[d]+=(U(d)*moments[d+1])<<e;
    }
    assert(((moments[1]-target)&((U(1)<<(cutoff+1))-1))==0);
    return {first,second};
}
void insert(std::vector<Row>& rows,int n,const std::vector<int>& marks){
    int p=n+2;
    U target=0,mask=0;
    for(auto e:marks)mask|=U(1)<<e;
    std::vector<std::pair<int,int>> terms={{0,0}};
    for(auto e:marks){
        auto len=terms.size();
        for(unsigned j=0;j<len;j++)terms.emplace_back(terms[j].first+e,terms[j].second+1);
    }
    for(auto [sum,i]:terms)if(sum<=cutoff)target+=(factorial[i+2]/2)<<sum;
    auto [one,two]=low_coefficients(target);
    for(int dyadic=0;dyadic<32;dyadic++){
        if(W(factorial[p])< (W(1)<<dyadic) || W(factorial[p])*2>=(W(1)<<(dyadic+4)))continue;
        W center=0;
        for(auto [sum,i]:terms){
            int shift=precision-dyadic-1-sum;
            if(shift>=0)center+=W(factorial[p-i])<<shift;
            else if(-shift<64)center+=factorial[p-i]>>(-shift);
        }
        if(center>=Q/2&&center<3*Q)rows.push_back({center,mask,one,two,dyadic});
    }
}
void generate(std::vector<Row>& rows,int n,std::vector<int>& marks,int start){
    insert(rows,n,marks);
    if(int(marks.size())==n-1)return;
    for(int e=start;e<=cutoff;e++){
        marks.push_back(e);
        generate(rows,n,marks,e+1);
        marks.pop_back();
    }
}
void run(int n){
    std::vector<Row> rows;
    std::vector<int> marks;
    generate(rows,n,marks,1);
    std::sort(rows.begin(),rows.end(),[](const Row&a,const Row&b){return a.center<b.center;});
    W low=Q,high=Q,uncertainty=(W(1)<<n)+16*(Q/H);
    U coarse=0, survivors=0,tested=0;
    for(U m=2;m<=limit;m++){
        W l=low*m,h=high*m;
        int k=63-__builtin_clzll(m);
        if(l>=(Q<<(k+1)))k++;
        low=l>>k;high=ceiling(h,W(1)<<k);
        assert(low>=Q&&low<2*Q&&high<3*Q);
        if(m<2003||m%2==0)continue;
        tested++;
        W end=high+ceiling(high,m-1);
        auto it=std::lower_bound(rows.begin(),rows.end(),low-uncertainty,
            [](const Row& a,W x){return a.center<x;});
        for(;it!=rows.end()&&it->center<=end;it++){
            coarse++;
            W den1=H*m, den2=den1*(m-1);
            W minval=low+low*it->first/den1+low*it->second/den2;
            W maxval=high+ceiling(high*(it->first+1),den1)
                +ceiling(high*(it->second+cutoff+2),den2)
                +ceiling(high,W(m)*m*(m-1));
            if(minval>it->center+uncertainty||maxval<it->center)continue;
            std::cout<<"candidate "<<n<<" "<<m<<" "<<it->mask<<" "<<it->shift<<"\n";
            survivors++;
        }
    }
    std::cout<<"summary "<<n<<" "<<rows.size()<<" "<<tested<<" "<<coarse<<" "<<survivors<<"\n";
}
int main(){run(3);run(5);}
