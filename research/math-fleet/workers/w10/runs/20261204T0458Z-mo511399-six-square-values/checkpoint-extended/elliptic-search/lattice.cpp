#include "ec_exact.hpp"
static void curve_search(const Z&t,const Z&s,int n) {
    Curve cv;cv.a=1;cv.b=12*t+7;cv.c=12*t*t+19*t+8;cv.d=cv.a*cv.b*cv.c;
    cv.A=cv.a*cv.b+cv.a*cv.c+cv.b*cv.c;cv.B=cv.d*(cv.a+cv.b+cv.c);
    cv.e={-cv.a*cv.b,-cv.a*cv.c,-cv.b*cv.c};
    for(int i=0;i<3;i++)cv.k[i]=(cv.e[i]-cv.e[(i+1)%3])*(cv.e[i]-cv.e[(i+2)%3]);
    std::array<Z,6> xs{0,t,(21*t+13-3*s)/2,4*t+1,(21*t+13+3*s)/2,(16*t*t+20*t+5)*(144*t*t*t+276*t*t+157*t+24)};
    for(auto x:xs) (void)point(x,cv);
    auto m0=multiples(point(xs[0],cv),n,cv),m1=multiples(point(xs[2],cv),n,cv),m2=multiples(point(xs[3],cv),n,cv);
    std::vector<Hom> h2(2*n+1);
    for(int k=-n;k<=n;k++)if(!m2[n+k].infinity)h2[n+k]=hom(m2[n+k]);
    Stats stat;
    for(int a=0;a<=n;a++)for(int b=-(n-a);b<=n-a;b++){
        if(a==0&&b<0)continue;
        Point p=add(m0[n+a],m1[n+b],cv);Hom hp;
        if(!p.infinity)hp=hom(p);
        const int rad=n-a-std::abs(b);
        for(int c=-rad;c<=rad;c++) {
            if(a==0&&b==0&&c<=0)continue;
            ++stat.vectors;
            const Point&q=m2[n+c];
            if(p.infinity||q.infinity||p.x==q.x){
                Point r=add(p,q,cv);
                if(!r.infinity)inspect(r.x.get_num(),r.x.get_den(),cv,xs,stat,a,b,c);
                continue;
            }
            const Hom&hq=h2[n+c];
            Z x1=hp.X*hq.Z2,x2=hq.X*hp.Z2,H=x2-x1,R=hq.Y*hp.Z3-hp.Y*hq.Z3;
            Z H2=H*H,W=hp.Z2*hq.Z2,N=R*R-H2*(cv.A*W+x1+x2),D=W*H2;
            inspect(N,D,cv,xs,stat,a,b,c);
        }
    }
    std::cout<<"t "<<t<<" s "<<s<<" radius "<<n<<" vectors "<<stat.vectors<<" torsion_candidates "<<stat.candidates<<" positive_known_hits "<<stat.integral-stat.fresh<<" new "<<stat.fresh<<std::endl;
}
int main(int argc,char**argv) {
    if(argc!=3)throw std::runtime_error("usage: lattice count radius");
    int count=std::stoi(argv[1]),n=std::stoi(argv[2]);
    std::vector<std::pair<Z,Z>> v;
    for(auto [u0,s0]:std::vector<std::pair<int,int>>{{1,1},{10,2},{34,6},{109,19}}){
        Z u=u0,s=s0;
        for(int k=0;k<2*count+3;k++) {
            if(u>23 && (u-23)%33==0)v.emplace_back((u-23)/33,s);
            Z uu=23*u+132*s,ss=4*u+23*s;u=uu;s=ss;
        }
    }
    std::sort(v.begin(),v.end());
    for(int j=0;j<count;j++)curve_search(v.at(j).first,v.at(j).second,n);
}
