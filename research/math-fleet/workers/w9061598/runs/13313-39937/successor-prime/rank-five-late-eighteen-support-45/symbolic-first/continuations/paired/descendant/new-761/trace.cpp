#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Family { mpz_class j, d; unsigned count; };
mpz_class powz(const mpz_class &x, unsigned n) {
    mpz_class y;
    mpz_pow_ui(y.get_mpz_t(), x.get_mpz_t(), n);
    return y;
}
mpz_class norm(const mpz_class &x, const mpz_class &n) {
    mpz_class y;
    mpz_mod(y.get_mpz_t(), x.get_mpz_t(), n.get_mpz_t());
    return y;
}
mpz_class intervalProduct(const std::vector<Family> &rows, size_t lo, size_t hi,
                          const mpz_class &c) {
    std::vector<mpz_class> values;
    for (size_t i=lo; i<hi; ++i) {
        mpz_class x=rows[i].j*rows[i].d, y=rows[i].d+1, x2=x*x, y2=y*y, u=x, v=y;
        for (unsigned a=1;a<=59;a+=2) {
            values.push_back(u*c+v);
            u*=x2;
            v*=y2;
        }
    }
    while (values.size()>1) {
        std::vector<mpz_class> next;
        next.reserve((values.size()+1)/2);
        for (size_t i=0;i<values.size();i+=2) {
            if (i+1<values.size()) values[i]*=values[i+1];
            next.push_back(std::move(values[i]));
        }
        values=std::move(next);
    }
    return values.at(0);
}
mpz_class scalar(const mpz_class &t,const mpz_class &e,const mpz_class &n) {
    mpz_class x=2,y=t;
    for (auto at=mpz_sizeinbase(e.get_mpz_t(),2);at-- >0;) {
        mpz_class cross=norm(x*y-t,n);
        if(mpz_tstbit(e.get_mpz_t(),at)) { y=norm(y*y-2,n); x=std::move(cross); }
        else { x=norm(x*x-2,n); y=std::move(cross); }
    }
    return x;
}
mpz_class quadratic(const mpz_class &t,const mpz_class &e,const mpz_class &n) {
    mpz_class a=0,b=1;
    for (auto at=mpz_sizeinbase(e.get_mpz_t(),2);at-- >0;) {
        mpz_class aa=norm(a*a,n), c=norm(t*aa+2*a*b,n), d=norm(b*b-aa,n);
        if(mpz_tstbit(e.get_mpz_t(),at)) {a=norm(t*c+d,n); b=-c;}
        else {a=std::move(c);b=std::move(d);}
    }
    return norm(t*a+2*b,n);
}
mpz_class gcd2(const mpz_class &n,const mpz_class &v) {
    mpz_class g;mpz_gcd(g.get_mpz_t(),n.get_mpz_t(),v.get_mpz_t());return g;
}
int main(int argc,char **argv) {
    if(argc!=9) throw std::runtime_error("arguments: families seeds from until trace-index method group-prefix output-file");
    std::ifstream fams(argv[1]),seedfile(argv[2]);
    std::vector<Family> rows;Family row;
    while(fams>>row.j>>row.d>>row.count)rows.push_back(row);
    std::vector<std::pair<int,mpz_class>> seeds;int discr;mpz_class seed;
    while(seedfile>>discr>>seed) seeds.emplace_back(discr,seed);
    size_t from=std::stoul(argv[3]),until=std::stoul(argv[4]),idx=std::stoul(argv[5]);
    std::string method=argv[6],prefix=argv[7];
    if(!(from<until&&until<=rows.size()&&idx<seeds.size()&&(method=="scalar"||method=="quadratic")))throw std::runtime_error("invalid range or method");
    const mpz_class c=(powz(2,3328)+1)/((powz(2,256)+1)*13313*39937);
    if(c*(powz(2,256)+1)*13313*39937!=powz(2,3328)+1)throw std::runtime_error("cofactor");
    for(unsigned t=3;t<10;t++)for(unsigned e=1;e<=24;e++) {
        mpz_class x=2, y=t;
        for(unsigned i=0;i<e;i++){mpz_class z=norm(t*y-x,1373);x=y;y=std::move(z);}
        if(scalar(t,e,1373)!=x||quadratic(t,e,1373)!=x)throw std::runtime_error("direct small-trace fixture failed");
    }
    auto exponent=intervalProduct(rows,from,until,c);
    const auto &t=seeds.at(idx).second;
    mpz_class residue=method=="scalar"?scalar(t,exponent,c):quadratic(t,exponent,c);
    mpz_class common=gcd2(c,residue-2);
    unsigned labels=0;for(size_t i=from;i<until;i++)labels+=rows[i].count;
    std::ofstream out(argv[8]);if(!out)throw std::runtime_error("cannot write receipt");
    out<<"{\"sector\":\""<<prefix<<"\",\"method\":\""<<method<<"\",\"first\":"<<from
       <<",\"end\":"<<until<<",\"intervals\":"<<labels<<",\"i\":"<<idx
       <<",\"d\":"<<seeds.at(idx).first<<",\"bits\":"<<mpz_sizeinbase(exponent.get_mpz_t(),2)
       <<",\"result\":\""<<residue<<"\",\"gcd\":\""<<common<<"\"}\n";
    out.close();std::cout<<prefix<<" "<<method<<" "<<from<<" "<<until<<" "<<idx<<" "<<labels<<" "<<common<<std::endl;
    return common==1?0:1;
}
