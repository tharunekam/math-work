#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

struct Poly {
    array<int, 13> c{};
    int degree = -1;
};
struct Arithmetic {
    int p;
    vector<int> inverse;
    explicit Arithmetic(int prime) : p(prime), inverse(prime) {
        for (int i=1;i<p;i++) for (int j=1;j<p;j++)
            if (i*j%p==1) inverse[i]=j;
    }
    void trim(Poly& f) const {
        while (f.degree>=0 && f.c[f.degree]==0) --f.degree;
    }
    Poly multiply(const Poly& f,const Poly& g) const {
        Poly z;
        if (f.degree<0 || g.degree<0) return z;
        z.degree=f.degree+g.degree;
        for (int i=0;i<=f.degree;i++) for (int j=0;j<=g.degree;j++)
            z.c[i+j]=(z.c[i+j]+f.c[i]*g.c[j])%p;
        trim(z);
        return z;
    }
    Poly divide(Poly f,const Poly& g,bool quotient) const {
        assert(g.degree>=0);
        Poly q;
        q.degree=f.degree-g.degree;
        for (int i=f.degree;i>=g.degree;i--) {
            int v=f.c[i]*inverse[g.c[g.degree]]%p;
            q.c[i-g.degree]=v;
            for (int j=0;j<=g.degree;j++)
                f.c[i-g.degree+j]=(f.c[i-g.degree+j]-v*g.c[j]%p+p)%p;
        }
        trim(f);
        trim(q);
        if (quotient) {
            assert(f.degree<0);
            return q;
        }
        return f;
    }
    Poly gcd(Poly f,Poly g) const {
        while (g.degree>=0) {
            Poly r=divide(f,g,false);
            f=g;
            g=r;
        }
        if (f.degree>=0) {
            int z=inverse[f.c[f.degree]];
            for (int i=0;i<=f.degree;i++) f.c[i]=f.c[i]*z%p;
        }
        return f;
    }
    bool allowed(int a,int b,int c,int d,int e) const {
        Poly u,x;
        u.degree=x.degree=2;
        u.c[0]=b;u.c[2]=a;
        x.c[0]=e;x.c[1]=d;x.c[2]=c;
        trim(u);trim(x);
        Poly A=x;
        A.c[0]=(A.c[0]+1)%p;A.degree=max(A.degree,0);trim(A);
        Poly B=multiply(u,x);
        B.degree=max(B.degree,x.degree);
        for (int i=0;i<=x.degree;i++) B.c[i]=(B.c[i]+x.c[i])%p;
        B.c[0]=(B.c[0]+1)%p;B.degree=max(B.degree,0);trim(B);
        Poly C=multiply(multiply(u,u),x);
        C.c[0]=(C.c[0]+1)%p;C.degree=max(C.degree,0);trim(C);
        Poly f=multiply(multiply(A,B),C);
        if (f.degree<=2) return true;
        Poly derivative;
        derivative.degree=f.degree-1;
        for (int i=1;i<=f.degree;i++) derivative.c[i-1]=i*f.c[i]%p;
        trim(derivative);
        Poly g=gcd(f,derivative);
        if (g.degree<(f.degree-1)/2) return false;
        Poly w=divide(f,g,true);
        int odd_degree=0;
        for (int multiplicity=1;w.degree>0;multiplicity++) {
            Poly y=gcd(w,g),z=divide(w,y,true);
            if (multiplicity%2) odd_degree+=z.degree;
            if (odd_degree>2) return false;
            w=y;
            g=divide(g,y,true);
        }
        return true;
    }
};
int main() {
    Arithmetic field(17);
    uint64_t total=0;
    for (int a=1;a<17;a++) for (int c=1;c<17;c++)
        for (int b=0;b<17;b++) for (int e=0;e<17;e++) {
            assert(!field.allowed(a,b,c,1,e));
            total++;
        }
    assert(total==73984);
    cout<<"Verified all "<<total<<" normalized tuples at17."<<endl;
}
