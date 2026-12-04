#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>

using integer=__int128_t;
struct Triple { long x,y,z,S,H,P,K; uint64_t mask; };
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    const int n=std::atoi(argv[1]);
    if(n<6 || n>62)return 2;
    std::vector<Triple> rows;
    for(long x=1;x<=n;x++)for(long y=x+1;y<=n;y++)for(long z=y+1;z<=n;z++) {
        long S=x+y+z,H=x*y+x*z+y*z;
        rows.push_back({x,y,z,S,H,x*y*z,S*S-4*H,(UINT64_C(1)<<x)|(UINT64_C(1)<<y)|(UINT64_C(1)<<z)});
    }
    std::sort(rows.begin(),rows.end(),[](const Triple& a,const Triple& b){return a.P<b.P;});
    long disjoint=0,area=0,wholeA=0,wholeB=0,newton=0,real=0,repeated=0,squaredisc=0,found=0;
    for(size_t i=0;i<rows.size();i++){
        const auto& a=rows[i];
        for(size_t j=i+1;j<rows.size();j++){
            const auto& b=rows[j];long D=b.P-a.P;
            if(D*D>long(n)*n*n)break;
            if(!D || (a.mask&b.mask))continue;
            disjoint++;
            integer s=b.S-a.S,h=a.H-b.H,cn=s*(b.K-a.K),D2=integer(D)*D;
            if(cn<12*D2 || cn%(2*D2))continue;
            integer C=cn/(2*D2);area++;
            integer m=4*h+s*s,an=m*D+2*integer(a.P)*s*s;
            if(an<12*D2 || an%(2*D2))continue;
            wholeA++;integer A=an/(2*D2),bn=m*m+32*s*D-16*s*s*a.H;
            if(bn<176*D2 || bn%(16*D2))continue;
            wholeB++;integer B=bn/(16*D2);
            if(A*A<3*B || B*B<3*A*C)continue;
            newton++;
            integer disc=A*A*B*B-4*B*B*B-4*A*A*A*C-27*C*C+18*A*B*C;
            if(disc<=0){if(disc==0)repeated++;continue;}
            real++;
            long rt=long(std::sqrt((long double)disc));
            while(integer(rt)*rt>disc)rt--;
            while(integer(rt+1)*(rt+1)<=disc)rt++;
            if(integer(rt)*rt!=disc)continue;
            squaredisc++;
            for(long aa=1;integer(aa)*aa*aa<C;aa++){
                if(C%aa || integer(aa)*aa*aa-A*aa*aa+B*aa!=C)continue;
                for(long bb=aa+1;integer(aa)*bb*bb<C;bb++){
                    if(C%(aa*bb))continue;
                    integer cc=C/(aa*bb);
                    if(aa+bb+cc==A && aa*bb+aa*cc+bb*cc==B){
                        std::cout<<aa<<' '<<bb<<' '<<long(cc)<<" | "<<a.x<<' '<<a.y<<' '<<a.z<<" | "<<b.x<<' '<<b.y<<' '<<b.z<<'\n';
                        found++;
                    }
                }
            }
        }
    }
    std::cerr<<n<<' '<<rows.size()<<' '<<disjoint<<' '<<area<<' '<<wholeA<<' '<<wholeB<<' '<<newton<<' '<<real<<' '<<repeated<<' '<<squaredisc<<' '<<found<<'\n';
}
