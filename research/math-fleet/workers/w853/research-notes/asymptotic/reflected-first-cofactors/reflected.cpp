#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using Integer = mpz_class;
using std::vector;

// A fiber has r open rows and r-balance open columns. The first
// coordinate in each type counts the slots still carrying weight one.
struct Layer {
    int balance, limit;
    vector<int> offset;
    vector<Integer> count;
    Layer(int d,int top):balance(d),limit(top),offset(top+1) {
        int total=0;
        for(int r=0;r<=top;r++) {
            offset[r]=total;
            if(r>=d)total+=(r+1)*(r-d+1);
        }
        count.resize(total);
    }
    int index(int r,int a,int b)const{return offset[r]+a*(r-balance+1)+b;}
    const Integer& at(int r,int a,int b)const{return count[index(r,a,b)];}
};
Layer step(const Layer& in,bool row,int site,int limit,int n) {
    Layer out(in.balance+(row?1:-1),limit);
    int opening=n-1-2*site;
    for(int r=std::max(0,in.balance);r<=in.limit;r++) {
        int c=r-in.balance;
        for(int a=0;a<=r;a++)for(int b=0;b<=c;b++) {
            const Integer& x=in.at(r,a,b);
            if(!x)continue;
            if(row) {
                if(r+1<=limit) {
                    out.count[out.index(r+1,a+1,b)]+=x;
                    out.count[out.index(r+1,a,b)]+=opening*x;
                }
                if(r<=limit) {
                    if(b)out.count[out.index(r,a,b-1)]-=b*opening*x;
                    if(c>b)out.count[out.index(r,a,b)]+=(c-b)*x;
                }
            } else {
                if(r<=limit) {
                    out.count[out.index(r,a,b+1)]+=x;
                    out.count[out.index(r,a,b)]+=opening*x;
                }
                if(r && r-1<=limit) {
                    if(a)out.count[out.index(r-1,a-1,b)]-=a*opening*x;
                    if(r>a)out.count[out.index(r-1,a,b)]+=(r-a)*x;
                }
            }
        }
    }
    return out;
}
Integer glue(const Layer& left,const Layer& reflected,const vector<Integer>& factorial) {
    Integer result=0;
    for(int r=0;r<=std::min(left.limit,reflected.limit);r++)for(int a=0;a<=r;a++) {
        Integer subtotal=0;
        for(int b=0;b<=r;b++)
            subtotal+=left.at(r,a,b)*reflected.at(r,r-b,r-a)*factorial[b]*factorial[r-b];
        result+=subtotal*factorial[a]*factorial[r-a];
    }
    return result;
}
int main(int argc,char** argv) {
    if(argc!=2)return 1;
    int n=std::stoi(argv[1]);
    if(n<1||n>500)return 1;
    vector<Integer> factorial(n+1,1);
    for(int i=1;i<=n;i++)factorial[i]=i*factorial[i-1];
    vector<Layer> prefix; prefix.emplace_back(0,0);prefix[0].count[0]=1;
    for(int p=0;p<n;p++) {
        auto rows=step(prefix.back(),true,p,std::min(p+1,n-p),n);
        prefix.push_back(step(rows,false,p,std::min(p+1,n-p-1),n));
    }
    Integer unit=Integer(1)<<n;
    auto unscale=[&](const Integer& x,const Integer& d)->Integer{
        if(x%d!=0)throw std::runtime_error("edge normalization");
        return x/d;
    };
    Integer P=unscale(glue(prefix[n/2],prefix[n-n/2],factorial),unit);
    if(P!=unscale(prefix[n].count[0],unit))throw std::runtime_error("whole split");
    vector<vector<Integer>> cofactor(n,vector<Integer>(n));
    for(int i=0;2*i<n;i++) {
        Layer left=prefix[i];
        for(int j=i;j<n-i;j++) {
            Integer c=unscale(glue(left,prefix[n-j-1],factorial),unit/2);
            cofactor[i][j]=cofactor[j][i]=cofactor[n-1-i][n-1-j]=cofactor[n-1-j][n-1-i]=c;
            if(j+1<n-i) {
                int k=std::min(left.limit,n-j-2);
                auto cols=step(left,false,j,k,n);
                left=step(cols,true,j+1,std::min(left.limit+1,n-j-2),n);
            }
        }
    }
    std::cout<<P<<'\n';
    for(int i=0;i<n;i++) {
        Integer sum=0;
        for(int j=0;j<n;j++) {
            sum+=std::abs(i-j)*cofactor[i][j];
            if(j)std::cout<<' ';
            std::cout<<cofactor[i][j];
        }
        if(sum!=P)throw std::runtime_error("row Laplace");
        std::cout<<'\n';
    }
}
