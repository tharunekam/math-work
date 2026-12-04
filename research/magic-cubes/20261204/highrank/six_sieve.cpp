// Meet two rank-three partial sums. Right triples are packed into 64-bit masks.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

using Bits = std::uint64_t;
using id_type = std::uint16_t;
using Qpoint = std::array<mpq_class,2>;
struct Point { int x=-1, y=0; };
int mod(long long a,int p) { int r=int(a%p); return r<0?r+p:r; }

struct Level {
    int p, width, side, blocks;
    std::vector<id_type> left;
    std::vector<Bits> right;
    bool build(int prime,int H,const mpq_class& D,const std::array<Qpoint,9>& src) {
        p=prime; width=2*H+1; side=width*width*width; blocks=(side+63)/64;
        std::vector<int> inv(p),cube(p);
        inv[1]=1;
        for(int j=2;j<p;++j) inv[j]=mod(-(p/j)*inv[p%j],p);
        for(int j=0;j<p;++j) cube[mod(1LL*j*j*j,p)]=1;
        auto reduce=[&](const mpq_class& a) {
            int den=mpz_fdiv_ui(a.get_den_mpz_t(),p);
            return den?mod(mpz_fdiv_ui(a.get_num_mpz_t(),p)*inv[den],p):-1;
        };
        int rd=reduce(D); if(rd<=0) return false;
        std::array<Point,9> pts{};
        for(std::size_t i=0;i<src.size();++i) {
            pts[i]={reduce(src[i][0]),reduce(src[i][1])};
            if((pts[i].x<0)!=(pts[i].y<0)) throw std::runtime_error("bad projective reduction");
            if(pts[i].x>=0 && mod(1LL*pts[i].y*pts[i].y-1LL*pts[i].x*pts[i].x*pts[i].x-16LL*rd*rd,p))
                throw std::runtime_error("point off curve");
        }
        if(pts[0].x<0||pts[1].x<0||pts[0].y==pts[1].y) return false;
        std::vector<std::vector<int>> by_square(p);
        for(int j=0;j<p;++j)by_square[mod(j*j,p)].push_back(j);
        std::vector<Point> curve(1);
        std::vector<int> id(p*p,-1);
        for(int x=0;x<p;++x) for(int y:by_square[mod(1LL*x*x*x+16LL*rd*rd,p)]) {
            id[x*p+y]=curve.size(); curve.push_back({x,y});
        }
        int order=curve.size();
        auto index=[&](Point a) -> int {
            if(a.x<0) return 0;
            int q=id[a.x*p+a.y];
            if(q<0) throw std::runtime_error("point not indexed"); return q;
        };
        auto plus=[&](int i,int j) {
            if(!i) return j; if(!j) return i;
            auto a=curve[i],b=curve[j];
            if(a.x==b.x && mod(a.y+b.y,p)==0) return 0;
            int s=a.x==b.x?mod(3LL*a.x*a.x*inv[mod(2*a.y,p)],p):
                               mod((b.y-a.y)*inv[mod(b.x-a.x,p)],p);
            int x=mod(s*s-a.x-b.x,p);
            return index({x,mod(s*(a.x-x)-a.y,p)});
        };
        std::vector<int> table(order*order);
        for(int i=0;i<order;++i)for(int j=0;j<order;++j)table[i*order+j]=plus(i,j);
        std::array<std::vector<int>,6> multiples;
        for(int g=0;g<6;++g) {
            auto& a=multiples[g];a.resize(width);
            int gen=index(pts[3+g]);
            for(int i=1;i<=H;++i) {
                a[H+i]=table[a[H+i-1]*order+gen];
                Point q=curve[a[H+i]];
                a[H-i]=q.x<0?0:index({q.x,mod(-q.y,p)});
            }
        }
        auto triple=[&](int offset,int start) {
            std::vector<id_type> ids;
            ids.reserve(side);
            for(int i:multiples[offset])for(int j:multiples[offset+1]){
                int pair=table[table[start*order+i]*order+j];
                for(int k:multiples[offset+2])ids.push_back(table[pair*order+k]);
            }
            return ids;
        };
        left=triple(0,index(pts[0])); auto r=triple(3,0);
        int d=inv[mod(pts[1].y-pts[0].y,p)];
        std::vector<int> allowed(order);
        // At infinity y has cube unit (−1) in the formal parameter −x/y.
        allowed[0]=cube[d];
        for(int i=1;i<order;++i)
            allowed[i]=cube[mod((curve[i].y-pts[0].y)*d,p)];
        right.assign(order*blocks,0);
        for(int i=0;i<order;++i) {
            std::vector<int> allowed_r(order);
            for(int j=0;j<order;++j)allowed_r[j]=allowed[table[i*order+j]];
            for(int j=0;j<side;++j)if(allowed_r[r[j]])right[i*blocks+j/64]|=Bits(1)<<(j%64);
        }
        return true;
    }
};
bool prime(int n) { for(int d=2;d*d<=n;++d)if(n%d==0)return false;return true; }
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    int H=std::atoi(argv[1]),nprimes=std::atoi(argv[2]);
    if(H<1||H>60||nprimes<1||nprimes>90)return 2;
    std::ifstream src(argv[3]);
    mpq_class D;std::array<Qpoint,9> pts;
    src>>D;for(auto& q:pts)src>>q[0]>>q[1];
    if(!src)throw std::runtime_error("incomplete model");
    std::vector<Level> levels;
    for(int p=7;int(levels.size())<nprimes;p+=6)if(prime(p)){
        Level z;
        if(z.build(p,H,D,pts))levels.push_back(std::move(z));
    }
    int width=2*H+1,side=width*width*width,blocks=(side+63)/64;
    std::cerr<<"height "<<H<<" vectors "<<std::uint64_t(side)*side<<" primes";
    for(auto& z:levels)std::cerr<<" "<<z.p;
    std::cerr<<"\n";
    std::vector<const Bits*> mask(nprimes);std::uint64_t matches=0;
    for(int i=0;i<side;++i){
        for(int j=0;j<nprimes;++j)mask[j]=levels[j].right.data()+blocks*levels[j].left[i];
        for(int b=0;b<blocks;++b) {
            Bits current=mask[0][b];
            for(int j=1;j<nprimes&&current;++j)current &= mask[j][b];
            while(current){
                int j=64*b+std::countr_zero(current);
                std::cout<<i/(width*width)-H<<" "<<(i/width)%width-H<<" "<<i%width-H<<" "
                         <<j/(width*width)-H<<" "<<(j/width)%width-H<<" "<<j%width-H<<"\n";
                current &= current-1; ++matches;
            }
        }
    }
    std::cerr<<"survivors "<<matches<<"\n";
}
