#define main original_search_main
#include "../elliptic/quotient.cpp"
#undef main
#include <array>
using Point = std::array<long long,3>;
using Trio = std::array<int,3>;
struct Cubic {
    Prime& field;
    long long A,B;
    long long mod(long long x) const {return field.m(x);}
    Point normalize(Point v) const {
        for(auto &x:v)x=mod(x);
        for(auto x:v) if(x) {
            const long long inv=field.iv[x];
            for(auto &c:v)c=mod(c*inv);
            return v;
        }
        throw std::runtime_error("zero projective vector");
    }
    long long F(Point v)const {
        auto [x,y,z]=v;
        return mod(y*y*y-A*x*x*x+3*x*x*z-B*x*z*z+z*z*z);
    }
    Point grad(Point v)const {
        auto [x,y,z]=v;
        return {mod(-3*A*x*x+6*x*z-B*z*z),mod(3*y*y),
                mod(3*x*x-2*B*x*z+3*z*z)};
    }
    long long dot(Point a,Point b)const {
        return mod(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);
    }
    Point cross(Point a,Point b)const {
        return {mod(a[1]*b[2]-b[1]*a[2]),mod(a[2]*b[0]-b[2]*a[0]),
                mod(a[0]*b[1]-b[0]*a[1])};
    }
    Point chord(Point P,Point Q)const {
        long long s,t;
        if(P==Q) {
            Point tangent=grad(P);
            for(int i=0;i<3;i++) {
                Point choice{};choice[i]=1;
                auto v=cross(tangent,choice);
                if(v!=Point{} && normalize(v)!=P) {Q=normalize(v);break;}
            }
            s=F(Q);t=mod(-dot(grad(Q),P));
        } else {
            s=dot(grad(Q),P);t=mod(-dot(grad(P),Q));
        }
        Point ans{};
        for(int i=0;i<3;i++) ans[i]=mod(s*P[i]+t*Q[i]);
        ans=normalize(ans);
        if(F(ans)) throw std::runtime_error("point off cubic");
        return ans;
    }
};
int main(){
    long long tests=0,spurious=0,skipped=0,primes=0,finite=0;
    constexpr int D=30;
    for(int p=1009;primes<70;p++){
        bool prime=true;
        for(int d=2;d*d<=p;d++)if(p%d==0){prime=false;break;}
        if(!prime)continue;
        primes++;
        Prime field(p,D);
        for(int t=0;t<p;t++){
            long long u=field.cube(t),k=field.m(1-u);
            if(!u||!k)continue;
            auto mod=[&](long long x){return field.m(x);};
            const long long A=field.div(-17*u*u*u-129*u*u-69*u-1,field.cube(k));
            const long long B=field.div(3*(u*u+10*u+7),mod(k*k));
            const long long disc=mod(9*B*B-4*A*B*B*B-108-27*A*A+54*A*B);
            if(!disc){skipped++;continue;}
            Cubic C{field,A,B};
            Point O=C.normalize({0,-1,1}),G=C.chord(O,O),P=G;
            for(int n=1;n<=D;n++){
                auto minus=C.chord(P,G);
                for(int sign=0;sign<2;sign++){
                    const auto &Q=sign?minus:P;
                    bool allow=true;
                    if(Q[2]) {
                        finite++;
                        const long long z=field.div(Q[0],Q[2]);
                        allow=field.square[mod(u*z*z+field.div(u-1,3))];
                    }
                    const bool allowed=(field.bits[t]>>(2*(n-1)+sign))&1;
                    if(allow&&!allowed){std::cerr<<p<<' '<<t<<' '<<n<<' '<<sign<<" rejected incorrectly\n";return 1;}
                    if(!allow&&allowed)spurious++;
                    tests++;
                }
                P=C.chord(O,minus);
            }
        }
    }
    std::cout<<primes<<" primes, "<<tests<<" local bits, "<<finite<<" finite, "<<skipped<<" singular fibers, "<<spurious<<" conservative extra bits; all sound\n";
}
