#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using V = std::vector<Z>;
Z coeff(const V& a,int i) { return i>=0 && i < (int)a.size() ? a[i] : Z(0); }
V product(const V& a, const V& b, int cap) {
    V x(std::min(cap+1,(int)(a.size()+b.size()-1)));
    for (int i=0;i<(int)a.size();++i) for (int j=0;j<(int)b.size() && i+j<(int)x.size();++j)
        x[i+j]+=a[i]*b[j];
    return x;
}
// 2 P Q S' = (P'Q - P Q') S, S(0)=1.
V sqrt_ratio(const V& p,const V& q,int n) {
    V pq=product(p,q,n), diff(pq.size()), s(n+1); s[0]=1;
    for(int i=0;i<(int)p.size();++i) for(int j=0;j<(int)q.size() && i+j<(int)diff.size();++j)
        diff[i+j]+=(i-j)*p[i]*q[j];
    for(int i=1;i<=n;++i) {
        Z num=0;
        for(int m=1;m<=i && m<(int)pq.size();++m)
            num+=(diff[m]-2*(i-m)*pq[m])*s[i-m];
        if(!mpz_divisible_ui_p(num.get_mpz_t(),2*i)) throw std::runtime_error("noninteger series coefficient");
        mpz_divexact_ui(s[i].get_mpz_t(),num.get_mpz_t(),2*i);
    }
    return s;
}
V divide(const V& a,const Z& r,int n) {
    V y(n+1); for(int i=0;i<=n;++i) y[i]=coeff(a,i)+(i? r*y[i-1] : Z(0));
    return y;
}
Z determinant(std::vector<V> a) {
    int sign=1, n=a.size(); Z prev=1;
    for(int j=0;j<n-1;++j) {
        int i=j; while(i<n && a[i][j]==0) ++i;
        if(i==n) return 0;
        if(i!=j){std::swap(a[i],a[j]);sign=-sign;}
        for(i=j+1;i<n;++i) for(int s=j+1;s<n;++s){
            Z v=a[j][j]*a[i][s]-a[i][j]*a[j][s];
            if(!mpz_divisible_p(v.get_mpz_t(),prev.get_mpz_t())) throw std::runtime_error("Bareiss");
            mpz_divexact(a[i][s].get_mpz_t(),v.get_mpz_t(),prev.get_mpz_t());
        }
        prev=a[j][j];
    }
    return sign*a.back().back();
}
int main() {
    int d,bits; std::string a,b,c;
    while(std::cin>>d>>bits>>a>>b>>c) {
        if(b=="-") b="";
        int l=(d-a.size())/2,j=(d+1-b.size())/2,h=(d+2-c.size())/2;
        std::vector<int> ids(l+1);
        for(int& i:ids) std::cin>>i;
        Z k=1; k<<=bits;
        const Z alpha=4*k*k*(1-k), z=-4*k*(1-k)*(k+2);
        auto rev=[&](const std::string& s){ V v{1}; for(char t:s) {
            Z m; if(t=='I')m=alpha; else if(t=='O')m=0; else if(t=='Z')m=z;
            else if(t=='P')m=4*(1-k); else if(t=='Q')m=4*k*k*(1+k); else throw std::runtime_error("label");
            v=product(v,V{1,-m},2*d);
        } return v;};
        auto A=rev(a),B=rev(b),C=rev(c); V chat{1,-z,16*k*k*(1-k*k)};
        const int n1=d-1-j,n2=d-1-h;
        auto order=[&](int idx){return idx<n1 ? idx+j+1 : idx<n1+n2 ? idx-n1+h+1 : idx-n1-n2+d;};
        int maxorder=0;for(int i:ids)maxorder=std::max(maxorder,order(i));
        auto ca=product(chat,A,maxorder); auto s1=sqrt_ratio(A,B,maxorder),s2=sqrt_ratio(ca,C,maxorder);
        auto U=divide(product(B,s1,maxorder),alpha,maxorder),W=divide(product(C,s2,maxorder),z,maxorder);
        auto D1=divide(A,alpha,maxorder),D2=divide(ca,z,maxorder);
        std::vector<V> matrix;
        for(int row:ids){
            int n=order(row); V v(l+1);
            for(int i=0;i<=l;++i){
                if(row<n1) v[i]=coeff(s1,n-i);
                else if(row<n1+n2) v[i]=coeff(s2,n-i);
                else {
                    // Full products reduce by S1^2=A/B, S2^2=(chat*A)/C.
                    v[i]=coeff(D1,n-i)-coeff(D2,n-i);
                    for(int t=0;t<=j-i;++t) v[i]-=s1[t]*coeff(U,n-i-t);
                    for(int t=0;t<=h-i;++t) v[i]+=s2[t]*coeff(W,n-i-t);
                }
            }
            matrix.push_back(v);
        }
        Z det=determinant(matrix), digit, half=k/2;
        while(det != 0){
            mpz_fdiv_r_2exp(digit.get_mpz_t(),det.get_mpz_t(),bits);
            if(digit>half)digit-=k;
            std::cout<<digit.get_str(16)<<" ";
            det-=digit; det>>=bits;
        }
        std::cout<<"!\n"<<std::flush;
    }
}
