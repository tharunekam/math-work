// Exact ordered signed-coordinate counts, using a non-wrapping NTT modulo 998244353.
// Usage: shell_coupling [upper_bound ≤ 1048575].
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>

using V=std::vector<int>;
using I=std::int64_t;
constexpr int P=998244353;
int mul(int a,int b){return int(I(a)*b%P);}
int power(int a,int e){
    int s=1;
    for(;e;e/=2){if(e%2)s=mul(s,a);a=mul(a,a);}return s;
}
void ntt(V& a,bool inverse){
    int n=int(a.size());
    for(int i=1,j=0;i<n;++i){
        int bit=n>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;
        if(i<j)std::swap(a[i],a[j]);
    }
    for(int len=2;len<=n;len*=2){
        int t=power(3,(P-1)/len);if(inverse)t=power(t,P-2);
        for(int j=0;j<n;j+=len){
            int w=1;
            for(int k=0;k<len/2;++k){
                int u=a[j+k],v=mul(w,a[j+k+len/2]);
                int plus=u+v;if(plus>=P)plus-=P;
                int minus=u-v;if(minus<0)minus+=P;
                a[j+k]=plus;a[j+k+len/2]=minus;w=mul(w,t);
            }
        }
    }
    if(inverse){int inv=power(n,P-2);for(int& v:a)v=mul(v,inv);}
}
bool smooth(int n,int p){
    if(!n)return false;
    for(int q:{2,p})while(n%q==0)n/=q;
    return n==1;
}
struct Record{
    int n=0,T=0,U=0,Vv=0,J=0;
    long double ratio=1e100L;
    void add(int x,int t,int u,int v,int j){
        long double q=static_cast<long double>(t)*j/(static_cast<long double>(u)*v);
        if(q<ratio){n=x;T=t;U=u;Vv=v;J=j;ratio=q;}
    }
};
int main(int argc,char**argv){
    int N=argc>1?std::atoi(argv[1]):1048575;
    assert(N>6&&N<=1048575);
    // Every coefficient is bounded by r4(n)≤8 sigma(n)≤8n(1+log n)<P.
    assert(8.0*N*(1+std::log(N))<P);
    int len=1;while(len<=4*N)len*=2;
    V t(len),a(len),b(len);
    t[0]=1;
    for(int i=1;i*i<=N;++i){
        t[i*i]=2;
        if(smooth(i,3))a[i*i]=2;
        if(smooth(i,5))b[i*i]=2;
    }
    ntt(t,false);ntt(a,false);ntt(b,false);
    V tt(len),u(len),v(len),j(len);
    for(int i=0;i<len;++i){
        int t2=mul(t[i],t[i]),t3=mul(t2,t[i]);
        tt[i]=mul(t2,t2);u[i]=mul(a[i],t3);v[i]=mul(b[i],t3);
        j[i]=mul(mul(a[i],b[i]),t2);
    }
    ntt(tt,true);ntt(u,true);ntt(v,true);ntt(j,true);
    // Independently check the unrestricted shell coefficient for every n.
    V jacobi(N+1);
    for(int d=1;d<=N;++d)if(d%4)
        for(int n=d;n<=N;n+=d)jacobi[n]+=8*d;
    // Classify the restricted coordinate square modulo 8 as 1, 4 or 0.
    // Reuse the existing transformed theta^3 factor to obtain one-coordinate
    // marginal counts in these three phases without any probability model.
    std::array<int,3> phase={1,4,0};
    std::array<V,3> u_phase,v_phase;
    for (int k=0;k<3;++k){
        for(int base:{3,5}){
            V bucket(len);
            for(int i=1;i*i<=N;++i)
                if((i*i)%8==phase[k] && smooth(i,base))bucket[i*i]=2;
            ntt(bucket,false);
            for(int i=0;i<len;++i)bucket[i]=mul(bucket[i],mul(t[i],mul(t[i],t[i])));
            ntt(bucket,true);
            bucket.resize(N+1);
            (base==3?u_phase:v_phase)[k]=std::move(bucket);
        }
    }
    std::array<Record,8> records;
    std::array<long double,8> gate_min;gate_min.fill(1e100L);
    std::array<int,8> gate_arg{};
    std::array<I,8> gate_mass{};
    std::array<int,8> count{};
    for(int n=2;n<=N;++n){
        assert(tt[n]==jacobi[n]);
        if(n%4==0)continue;
        assert(u[n]&&v[n]&&j[n]<=u[n]&&j[n]<=v[n]);
        records[n%8].add(n,tt[n],u[n],v[n],j[n]);++count[n%8];
        assert(u_phase[0][n]+u_phase[1][n]+u_phase[2][n]==u[n]);
        assert(v_phase[0][n]+v_phase[1][n]+v_phase[2][n]==v[n]);
        I mass=0;
        for(int aidx=0;aidx<3;++aidx)for(int cidx=0;cidx<3;++cidx){
            int rem=(n%8-phase[aidx]-phase[cidx]+16)%8;
            if(rem!=3 && rem!=6 && rem!=7)
                mass+=I(u_phase[aidx][n])*v_phase[cidx][n];
        }
        assert(mass>0);
        // Test advertised thresholds in exact integer arithmetic; decimals below
        // only display the minima.
        assert(10*I(tt[n])*j[n]>=mass);
        assert(100*I(tt[n])*j[n]>=9*I(u[n])*v[n]);
        long double gated=static_cast<long double>(tt[n])*j[n]/mass;
        if(gated<gate_min[n%8]){
            gate_min[n%8]=gated;gate_arg[n%8]=n;gate_mass[n%8]=mass;
        }
    }
    std::cout<<"exact thresholds checked: raw=9/100, mod8-compatible=1/10\n";
    std::cout<<"N="<<N<<" transform_length="<<len<<" exact_modulus="<<P<<"\n"
             <<std::setprecision(14);
    for(int r:{1,2,3,5,6,7}){
        auto m=records[r];
        std::cout<<"r="<<r<<" count="<<count[r]<<" min_ratio="<<double(m.ratio)
                 <<" n="<<m.n<<" T="<<m.T<<" U="<<m.U<<" V="<<m.Vv<<" J="<<m.J<<"\n";
        int x=gate_arg[r];
        std::cout<<"r="<<r<<" min_gated_ratio="<<double(gate_min[r])
                 <<" n="<<x<<" T="<<tt[x]<<" J="<<j[x]
                 <<" gated_product="<<gate_mass[r]<<"\n";
    }
}
