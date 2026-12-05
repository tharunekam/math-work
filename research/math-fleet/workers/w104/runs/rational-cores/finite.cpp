#include "field-poly.hpp"
static Poly bits(const std::string& s) {
    Poly out;
    for(auto it=s.rbegin();it!=s.rend();++it){
        const unsigned v=*it>='a'?*it-'a'+10:*it-'0';
        for(unsigned j=0;j<4;++j)out.push_back((v>>j)&1);
    }
    trim(out);
    return out;
}
static Elem eval(const Field& f,const Poly& p,Elem x) {
    Elem y=0;
    for(auto it=p.rbegin();it!=p.rend();++it)y=f.mul(y,x)^*it;
    return y;
}
int main(int argc,char** argv) {
    const int limit=argc>1?std::stoi(argv[1]):100;
    int m,a,b; Word low;
    std::string ns,ds;
    while(std::cin>>m>>a>>b>>low>>ns>>ds) {
        if(m<3||m>104)return 2;
        const Field f{m,low,(Elem(1)<<m)-1};
        const Poly num=bits(ns),den=bits(ds);
        std::mt19937_64 rng(20261205+65537*m+1021*a+b);
        bool done=false;
        for(int trial=0;trial<limit&&!done;++trial) {
            Elem t=sample(f,rng);
            if(!t)continue;
            Elem z=eval(f,den,t);
            if(!z)continue;
            Elem output=f.mul(eval(f,num,t),f.power(z,f.mask-1));
            if(output==0||output==1)continue;
            Poly p=num;
            for(unsigned j=0;j<den.size();++j)if(den[j])p[j]^=output;
            p=monic(f,p);
            Poly q{0,1};
            for(int j=0;j<m;++j)q=square(f,q,p);
            add(q,Poly{0,1});
            Poly split=gcd(f,p,q);
            if(split.size()<4)continue;
            std::vector<Elem> pts;
            roots(f,split,rng,pts);
            if(pts.size()<3)return 3;
            pts.resize(3);
            std::sort(pts.begin(),pts.end());
            if(!pts[0] || std::adjacent_find(pts.begin(),pts.end())!=pts.end())return 4;
            for(auto v:pts)if(!eval(f,den,v)||eval(f,num,v)!=f.mul(output,eval(f,den,v)))return 5;
            std::cout<<m<<" "<<a<<" "<<b<<" "<<low<<" "<<hex(output);
            for(auto v:pts)std::cout<<" "<<hex(v);
            std::cout<<" "<<trial<<"\n"<<std::flush;
            done=true;
        }
        if(!done)std::cerr<<m<<" "<<a<<" "<<b<<"\n"<<std::flush;
    }
}
