#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>

using std::array;
using std::vector;
using Triple = array<int,3>;
using Coeff = array<int,2>;
using Word = std::uint64_t;

int mod(int n,int p) {n%=p;return n<0?n+p:n;}
int ipow(int a,int m,int p) {
    int r=1;
    for (;m;m/=2,a=int((long long)a*a%p)) if(m&1) r=int((long long)r*a%p);
    return r;
}
bool prime(int n) {
    if(n<2)return false;
    for(int i=2;i*i<=n;i++)if(n%i==0)return false;
    return true;
}

// Packed polynomial basis, with primitive-element logarithms for products.
// For degree 2 use w²=eta. For degree 3 use w³=A*w+B.
struct Field {
    int p,k,q,A=0,B=0,p2;
    vector<int> lg,ex,fr,cu;
    vector<array<int,3>> roots;
    vector<unsigned char> nroots;
    explicit Field(int pp,int kk):p(pp),k(kk),q(1),p2(p*p) {
        for(int j=0;j<k;j++)q*=p;
        if(k==2) for(B=2;ipow(B,(p-1)/2,p)==1;B++) {}
        if(k==3) {
            bool ok=false;
            for(A=0;A<p&&!ok;A++) for(B=1;B<p;B++){
                bool root=false;for(int i=0;i<p;i++)if(mod(i*i%p*i-A*i-B,p)==0){root=true;break;}
                if(!root){ok=true;break;}
            }
            --A;assert(ok);
        }
        lg.assign(q,-1);ex.resize(2*(q-1));
        vector<int> primes;int m=q-1;
        for(int l=2;l*l<=m;l++)if(m%l==0){primes.push_back(l);while(m%l==0)m/=l;}
        if(m>1)primes.push_back(m);
        int g=k==1?2:p;
        for(;;g++){
            assert(g<q);bool primitive=true;
            for(int l:primes)if(slowpow(g,(q-1)/l)==1){primitive=false;break;}
            if(primitive)break;
        }
        int a=1;for(int i=0;i<q-1;i++){assert(lg[a]<0);lg[a]=i;ex[i]=ex[i+q-1]=a;a=slowmul(a,g);}
        assert(a==1);
        fr.resize(q);cu.resize(q);roots.resize(q);nroots.assign(q,0);
        for(int i=0;i<q;i++){
            fr[i]=pow(i,p);cu[i]=pow(i,3);
            auto& n=nroots[cu[i]];assert(n<3);roots[cu[i]][n++]=i;
        }
    }
    int slowmul(int x,int y)const {
        if(k==1)return x*y%p;
        int a=x%p,b=(x/p)%p,c=x/p2,d=y%p,e=(y/p)%p,f=y/p2;
        if(k==2)return (a*d+B*b*e)%p+p*((a*e+b*d)%p);
        int g=b*f+c*e,h=c*f;
        return mod(a*d+B*g,p)+p*mod(a*e+b*d+A*g+B*h,p)+p2*mod(a*f+b*e+c*d+A*h,p);
    }
    int slowpow(int a,int n)const {
        int v=1;for(;n;n/=2,a=slowmul(a,a))if(n&1)v=slowmul(v,a);return v;
    }
    int pow(int a,int n)const {return !a?(n?0:1):ex[(long long)lg[a]*n%(q-1)];}
    int mul(int a,int b)const {return !a||!b?0:ex[lg[a]+lg[b]];}
    int div(int a,int b)const {assert(b);return !a?0:ex[lg[a]-lg[b]+q-1];}
    int add(int a,int b)const {
        if(k==1)return (a+b)%p;
        return (a%p+b%p)%p+p*((a/p%p+b/p%p)%p)+p2*((a/p2+b/p2)%p);
    }
    int sub(int a,int b)const {
        if(k==1)return (a-b+p)%p;
        return (a%p-b%p+p)%p+p*((a/p%p-b/p%p+p)%p)+p2*((a/p2-b/p2+p)%p);
    }
};
struct Point {int x=-1,y=-1;bool operator==(const Point&)const=default;};
Point add(const Field& f,Point a,Point b) {
    if(a.x<0)return b;if(b.x<0)return a;
    int s;
    if(a.x==b.x) {
        if(!f.add(a.y,b.y))return {};
        assert(a.y==b.y);
        s=f.div(f.mul(3%f.p,f.mul(a.x,a.x)),f.add(a.y,a.y));
    }else s=f.div(f.sub(b.y,a.y),f.sub(b.x,a.x));
    int x=f.sub(f.sub(f.mul(s,s),a.x),b.x);
    return {x,f.sub(f.mul(s,f.sub(a.x,x)),a.y)};
}
Point fer(const Field& f,int lo,int hi,int w,int D) {
    int den=f.sub(hi,lo);
    if(!den)return {};
    return {f.div(f.mul(12*D%f.p,w),den),f.div(f.mul(36*D%f.p,f.add(lo,hi)),den)};
}
struct Curve {
    const Field& f;int d,order;
    vector<Point> pts;vector<int> idx,tab;
    Curve(const Field& base,int gap):f(base),d(gap) {
        int p=f.p;idx.assign(p*p,-1);pts.push_back({});
        for(int x=0;x<p;x++)for(int y=0;y<p;y++)
            if(mod(y*y-x*x%p*x+432*(d*d%p),p)==0){idx[x*p+y]=pts.size();pts.push_back({x,y});}
        order=pts.size();tab.resize(order*order);
        for(int i=0;i<order;i++)for(int j=0;j<order;j++)tab[i*order+j]=index(add(f,pts[i],pts[j]));
    }
    int index(Point P)const {if(P.x<0)return 0;assert(P.x<f.p&&P.y<f.p);int i=idx[P.x*f.p+P.y];assert(i>0);return i;}
    int sum(int a,int b)const {return tab[a*order+b];}
    int times(int a,int m)const {
        if(m<0){Point P=pts[a];if(P.x>=0)P.y=mod(-P.y,f.p);a=index(P);m=-m;}
        int r=0;for(;m;m/=2,a=sum(a,a))if(m&1)r=sum(r,a);return r;
    }
};

constexpr array<Coeff,3> axes={Coeff{0,1},Coeff{0,2},Coeff{1,2}};
struct Specialization {
    const Field& f;int u;
    array<Coeff,3> raw;Triple gaps;
    vector<Curve> curves;
    Specialization(const Field& base,int loc):f(base),u(loc) {
        int a=1,b=u,p=f.p;
        for(int i=0;i<=4;i++){
            if(i%2==0)raw[i/2]={a,b};
            if(i==4)break;
            int aa=f.cu[a],bb=f.cu[b],den=(aa+bb)%p;
            if(!den)throw std::domain_error("root pole");
            int an=f.div(f.mul(b,mod(2*aa-bb,p)),den),bn=f.div(f.mul(a,mod(2*bb-aa,p)),den);
            a=an;b=bn;
        }
        if(f.cu[u]==1)throw std::domain_error("zero old gap");
        for(int k=0;k<3;k++){
            auto [i,j]=axes[k];gaps[k]=mod(f.cu[raw[j][0]]-f.cu[raw[i][0]],p);
            if(!gaps[k])throw std::domain_error("singular column curve");
            curves.emplace_back(f,gaps[k]);
        }
    }
    Triple add3(Triple a,Triple b)const{
        for(int k=0;k<3;k++)a[k]=curves[k].sum(a[k],b[k]);return a;
    }
    Triple image(const Field& F,Triple z,int w)const {
        Triple out;
        for(int k=0;k<3;k++){
            auto [i,j]=axes[k];Point P=fer(F,z[i],z[j],w,gaps[k]),Q=P,S=P;
            for(int a=1;a<F.k;a++){if(Q.x>=0){Q.x=F.fr[Q.x];Q.y=F.fr[Q.y];}S=add(F,S,Q);}
            out[k]=curves[k].index(S);
        }
        return out;
    }
    vector<Triple> orbit_traces(const Field& F)const {
        vector<Triple> out;
        auto put=[&](Triple t,int w){
            Triple t1={F.fr[t[0]],F.fr[t[1]],F.fr[t[2]]};
            if(F.k>1&&(t1==t||t1<t))return;
            if(F.k==3){
                Triple t2={F.fr[t1[0]],F.fr[t1[1]],F.fr[t1[2]]};
                if(t2<t)return;
            }
            out.push_back(image(F,t,w));
        };
        for(int h=0;h<F.q;h++){
            int j3=F.add(F.cu[h],gaps[0]),k3=F.add(F.cu[h],gaps[1]);
            for(int i=0;i<F.nroots[j3];i++)for(int j=0;j<F.nroots[k3];j++)put({h,F.roots[j3][i],F.roots[k3][j]},1);
        }
        for(int i=0;i<F.nroots[1];i++)for(int j=0;j<F.nroots[1];j++)put({1,F.roots[1][i],F.roots[1][j]},0);
        return out;
    }
    vector<unsigned char> allowed(const Field& f2,const Field& f3,array<int,4>& counts)const{
        int n=curves[0].order*curves[1].order*curves[2].order;
        vector<unsigned char> ok(n);
        auto mark=[&](Triple a){ok[(a[1]*curves[2].order+a[2])*curves[0].order+a[0]]=1;};
        auto q1=orbit_traces(f),q2=orbit_traces(f2),q3=orbit_traces(f3);
        for(auto t:q3)mark(t);
        for(int i=0;i<(int)q1.size();i++){
            for(auto t:q2)mark(add3(q1[i],t));
            for(int j=0;j<=i;j++){
                auto s=add3(q1[i],q1[j]);for(int k=0;k<=j;k++)mark(add3(s,q1[k]));
            }
        }
        counts={int(q1.size()),int(q2.size()),int(q3.size()),int(std::count(ok.begin(),ok.end(),1))};
        return ok;
    }
};

struct Search {
    array<vector<Coeff>,3> coeff;
    int words,lines;
    vector<Word> surviving;
    vector<int> active;
    long long count=0;
    Search() {
        const Triple grams={15,255,240};
        for(int e=0;e<3;e++)for(int a=-43;a<=43;a++)for(int b=-43;b<=43;b++)
            if(grams[e]*(a*a+b*b)<=26988)coeff[e].push_back({a,b});
        words=(coeff[0].size()+63)/64;lines=coeff[1].size()*coeff[2].size();
        surviving.assign((size_t)lines*words,~Word(0));active.resize(lines);std::iota(active.begin(),active.end(),0);
        int n=coeff[0].size()%64;
        if(n)for(int l=0;l<lines;l++)surviving[(size_t)(l+1)*words-1]=(Word(1)<<n)-1;
        count=(long long)lines*coeff[0].size();
        std::cout<<"coefficient disks "<<coeff[0].size()<<" "<<coeff[1].size()<<" "<<coeff[2].size()<<" total "<<count<<std::endl;
    }
    void cut(const Specialization& s,const vector<unsigned char>& ok) {
        array<vector<int>,3> img;
        for(int k=0;k<3;k++){
            auto [i,j]=axes[k];const auto& E=s.curves[k];int g[2];
            for(int t=0;t<2;t++)g[t]=E.index(fer(s.f,s.raw[i][t],s.raw[j][t],1,s.gaps[k]));
            for(auto [a,b]:coeff[k])img[k].push_back(E.sum(E.times(g[0],a),E.times(g[1],b)));
        }
        int n0=s.curves[0].order,n1=s.curves[1].order,n2=s.curves[2].order;
        vector<Word> filters((size_t)n1*n2*words);
        for(int g=0;g<n1*n2;g++)
            for(int a=0;a<(int)coeff[0].size();a++)
                if(ok[g*n0+img[0][a]])filters[(size_t)g*words+a/64]|=Word(1)<<(a%64);
        long long now=0;vector<int> kept;
        for(int l:active){
            int i=l/coeff[2].size(),j=l%coeff[2].size(),g=img[1][i]*n2+img[2][j];
            Word* row=surviving.data()+(size_t)l*words;
            const Word* f=filters.data()+(size_t)g*words;
            int c=0;for(int q=0;q<words;q++){row[q]&=f[q];c+=__builtin_popcountll(row[q]);}
            if(c)kept.push_back(l);now+=c;
        }
        active.swap(kept);count=now;
    }
    void save(const char* path)const {
        std::ofstream os(path);os<<"a12 b12 a13 b13 a23 b23\n";
        for(int l:active)for(int w=0;w<words;w++){
            Word r=surviving[(size_t)l*words+w];
            while(r){
                int i=64*w+__builtin_ctzll(r);r&=r-1;
                for(auto c:{coeff[0][i],coeff[1][l/coeff[2].size()],coeff[2][l%coeff[2].size()]})os<<c[0]<<" "<<c[1]<<" ";
                os<<"\n";
            }
        }
    }
};

int main(int argc,char** argv){
    if(argc!=3){std::cerr<<"usage: cubic_traces prime_bound survivors.tsv\n";return 2;}
    int bound=std::stoi(argv[1]);Search search;
    for(int p=5;p<=bound;p++){
        if(!prime(p))continue;
        Field fp(p,1),f2(p,2),f3(p,3);
        int tested=0;
        for(int u=0;u<p;u++){
            try{
                Specialization S(fp,u);tested++;array<int,4> ns;
                auto ok=S.allowed(f2,f3,ns);long long before=search.count;search.cut(S,ok);
                if(before!=search.count)std::cout<<"cut p "<<p<<" u "<<u<<" orbit counts 1,2,3 "<<ns[0]<<" "<<ns[1]<<" "<<ns[2]<<" allowed "<<ns[3]<<" remain "<<search.count<<std::endl;
            } catch(const std::domain_error&) {}
        }
        std::cout<<"prime "<<p<<" specializations "<<tested<<" remaining "<<search.count<<std::endl;
        if(search.count<200000)search.save(argv[2]);
    }
}
