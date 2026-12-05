// Convert the degree-22 tower, Frobenius and reciprocal witnesses to direct
// one-polynomial-basis certificates. Every stored row verifies at increment one.
#include "tower_field.hpp"
#include <map>
#include <set>
#include <sstream>

struct Basis {
    const Field &field;
    U generator=0, low=0;
    std::array<U,22> pivots{}, labels{};
    explicit Basis(const Field &f):field(f) {
        for(U seed=2048;seed<4096;seed++) {
            bool primitive=true;
            for(U prime:{3U,23U,89U,683U}) {
                if(field.pow(seed,((1U<<22)-1)/prime)==1) primitive=false;
            }
            if(!primitive)continue;
            pivots.fill(0); labels.fill(0);
            U v=1,count=0;
            for(U k=0;k<22;k++) {
                U x=v,tag=U(1)<<k;
                for(int j=21;j>=0;j--)if((x>>j)&1U) {
                    if(pivots[j]) {x ^= pivots[j];tag ^= labels[j];}
                    else {pivots[j]=x;labels[j]=tag;count++;break;}
                }
                v=field.prod(v,seed);
            }
            if(count==22){generator=seed;low=encode(v);break;}
        }
        require(generator && (low&1) && encode(1)==1,"basis");
    }
    U encode(U x) const {
        U v=0;
        for(int i=21;i>=0;i--)if((x>>i)&1U){x^=pivots[i];v^=labels[i];}
        require(x==0,"incomplete basis");
        return v;
    }
};

static constexpr U q=2048, order=(1U<<22)-1;
U least(U x,U k=22) {
    U N=(1U<<k)-1,b=x;
    for(U j=1;j<k;j++){x=(x*2)%N;b=std::min(b,x);}
    return b;
}
U inverse(U a){
    int64_t r=order,b=a,x=0,y=1;
    while(b){int64_t t=r/b;int64_t nr=r-t*b; r=b;b=nr;int64_t nx=x-t*y;x=y;y=nx;}
    require(r==1,"exponent not a unit");
    return (x%order+order)%order;
}
std::vector<std::string> split(const std::string &s) {
    std::istringstream in(s);std::string part;std::vector<std::string> v;
    while(std::getline(in,part,','))v.push_back(part);
    return v;
}

int main(int argc,char**argv) {
    require(argc==5,"usage: compress base11.csv slice.csv final.csv base22.csv");
    Field f(11,5);Basis basis(f);
    U gen=0;
    for(U t=0;t<q;++t){
        U z=f.pack(t,3);
        if((f.square(z)^f.prod(3,z)^1)==0){gen=z;break;}
    }
    require(gen!=0,"torus generator absent");
    std::vector<U> lift(q/2+1);
    U z=1;
    for(U j=1;j<=q+1;j++){
        z=f.prod(z,gen);require((z==1)==(j==q+1),"torus order");
        if(j<=q/2)lift[j]=f.inv(z^1)&~U(1);
    }
    std::map<U,std::array<U,4>> saved;
    auto retain=[&](U d,std::array<U,3> x){
        U recip=inverse(d),a=least(d),c=least(recip),key=std::min(a,c);
        if(saved.count(key))return;
        U b=f.pow(x[0],d)^f.pow(x[0]^1,d);
        require(b!=0,"permutation zero difference");
        for(U v:x)require((f.pow(v,d)^f.pow(v^1,d))==b,"original witness");
        if(c<a){
            U ib=f.inv(b);
            for(U& v:x)v=f.prod(f.pow(v,d),ib);
            d=recip;
        }
        // Rotate the derivative's output by recomputing at the canonical exponent.
        require(least(d)==key,"alignment");
        U output=f.pow(x[0],key)^f.pow(x[0]^1,key);
        for(U& v:x){
            require((f.pow(v,key)^f.pow(v^1,key))==output,"canonical witness");
            v=basis.encode(v)&~U(1);
        }
        std::sort(x.begin(),x.end());
        require(x[0]<x[1]&&x[1]<x[2],"duplicates");
        saved.emplace(key,std::array<U,4>{basis.encode(output),x[0],x[1],x[2]});
    };
    std::set<U> base,positive;
    std::string line;
    {std::ifstream in(argv[1]);std::getline(in,line);while(std::getline(in,line)){
        auto a=split(line);if(a[2]=="2"||a[2]=="4")base.insert(std::stoul(a[0]));
    }}
    {std::ifstream in(argv[2]);std::getline(in,line);while(std::getline(in,line)){
        auto v=split(line);if(v[2]!="6")continue;
        U s=std::stoul(v[0]),r=std::stoul(v[1]),h=q+1;
        U d=s+(q-1)*(V((r+h-s)%h)*(q/2)%h);
        std::array<U,3>x;
        for(U i=0;i<3;i++){
            U k=std::stoul(v[4+i]);x[i]=(k<q?k:lift.at(k-q));
        }
        retain(d,x);
    }}
    {std::ifstream in(argv[3]);std::getline(in,line);while(std::getline(in,line)){
        auto a=split(line);require(a[3]=="6","final certificate");
        retain(std::stoul(a[2]),{U(std::stoul(a[5])),U(std::stoul(a[6])),U(std::stoul(a[7]))});
    }}
    {std::ifstream in(argv[4]);std::getline(in,line);while(std::getline(in,line)){
        positive.insert(std::stoul(split(line)[0]));
    }}
    U units=0,orbits=0,subexcluded=0,negative=0,good=0;
    for(U d=1;d<order;d++) {
        if(std::gcd(d,order)!=1)continue;
        units++;
        if(least(d)!=d)continue;
        orbits++;
        if(!base.count(least(d%(q-1),11))){subexcluded++;continue;}
        bool known=positive.count(d),bad=saved.count(std::min(d,least(inverse(d))));
        require(known!=bad,"missing or contradictory census");
        if(known)good++;else negative++;
    }
    require(base.size()==31&&positive.size()==21&&good==21&&orbits==120032
      &&negative==21121&&subexcluded+negative+good==orbits,"coverage");
    std::cerr<<"tower_generator="<<basis.generator<<" binary_modulus="<<((1<<22)|basis.low)
      <<" units="<<units<<" orbits="<<orbits<<" base_rejected="<<subexcluded
      <<" remaining_rejected="<<negative<<" reciprocal_certificates="<<saved.size()
      <<" positives="<<good<<"\n";
    std::cout<<"d,b,x0,x1,x2\n";
    for(const auto& e:saved)std::cout<<e.first<<','<<e.second[0]<<','<<e.second[1]<<','<<e.second[2]<<','<<e.second[3]<<'\n';
}
