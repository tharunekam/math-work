#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Digits = std::vector<int>;

struct Record { U key; int word, left; };
struct Event { int offset, coordinate; };
struct Cell { int left, right; Digits digits; };
int prime, prime_square, slope_modulus, modulus, size, depth, selected_slope;
Digits subgroup;
std::array<U,1000> weights;
std::vector<Record> outputs;
std::vector<U> bloom;
std::vector<I> depths;
I input_cells = 0, output_cells = 0, first_hits = 0;
I wide_output_rectangle = 0;
U mix(U x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
int power_mod(int a, int k, int n) {
    I z = 1;
    for (;k;k/=2) {if(k&1) z=z*a%n; a=I(a)*a%n;}
    return int(z);
}
Digits coordinates(int word) {
    int a = word % prime_square, c = word / prime_square;
    Digits result;
    for (int i=0; i<size; ++i) {
        I x = I(slope_modulus) * a * subgroup[i] + I(prime_square) * c * i;
        result.push_back(int(x % modulus));
    }
    return result;
}
int value(int base, int bin) {
    bin %= base;
    return base == 10 ? bin : std::abs(bin/10-bin%10);
}
Digits read_digits(int base, const Digits& coords, int offset) {
    Digits result;
    for (int x:coords) result.push_back(value(base,int((I(base)*x+offset)/modulus)));
    return result;
}
U triple(const Digits& v, int i) {
    return weights[100*v[i]+10*v[(i+1)%size]+v[(i+2)%size]];
}
std::vector<Cell> split(int base, const Digits& coords, int left, int right) {
    std::vector<int> cuts{left,right};
    for (int x:coords) {
        I u=I(base)*x+left;
        for (I k=left+modulus-u%modulus; k<right; k+=modulus) cuts.push_back(int(k));
    }
    std::sort(cuts.begin(),cuts.end());
    cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
    std::vector<Cell> result;
    for (std::size_t i=1;i<cuts.size();++i) {
        if(cuts[i-1]<cuts[i]) result.push_back({cuts[i-1],cuts[i],read_digits(base,coords,cuts[i-1])});
    }
    return result;
}
std::vector<Cell> advance(int base, const Digits& coords, int left, int right) {
    // The offsets follow the decimal shift on the circle. Units are 1/(base*modulus).
    int circle=base*modulus;
    int from=I(10)*left%circle;
    I width=I(10)*(right-left);
    if(width>=circle) return split(base,coords,0,circle);
    if(from+width<=circle) return split(base,coords,from,int(from+width));
    auto result=split(base,coords,from,circle);
    auto wrap=split(base,coords,0,int(from+width-circle));
    result.insert(result.end(),wrap.begin(),wrap.end());
    return result;
}
void refine(int level, Digits a, int left, int right, Digits b, int lo, int hi) {
    ++depths[level];
    if(level==depth) return;
    for(int& x:a) x=I(10)*x%modulus;
    for(int& x:b) x=I(10)*x%modulus;
    auto in=advance(100,a,left,right),out=advance(10,b,lo,hi);
    for(const auto& s:in) for(const auto& t:out) {
        if(s.digits==t.digits) refine(level+1,a,s.left,s.right,b,t.left,t.right);
    }
}
void handle(bool out, U key, int word, int lo, int hi,const Digits& v) {
    if(lo>=hi) return;
    if(out) {outputs.push_back({key,word,lo});++output_cells;return;}
    ++input_cells;
    U bit=key&((1u<<24)-1);
    if(!(bloom[bit/64]&(U(1)<<(bit%64)))) return;
    auto it=std::lower_bound(outputs.begin(),outputs.end(),key,[](const Record& r,U k){return r.key<k;});
    if(it==outputs.end()||it->key!=key) return;
    ++first_hits;
    for(;it!=outputs.end()&&it->key==key;++it) {
        // At least one reduced fraction has the full prime-square part.
        if(word%prime_square==0 && it->word%prime_square==0) continue;
        auto b=coordinates(it->word);
        auto w=read_digits(10,b,it->left);
        int end=10*modulus;
        for(int x:b) end=std::min(end,it->left+modulus-int((I(10)*x+it->left)%modulus));
        // Output cells change at every boundary, including those with equal coordinates.
        if(end<=it->left) std::abort();
        int rotations=(it->word==0?1:size);
        for(int k=0;k<rotations;++k) {
            if(v==w) refine(1,coordinates(word),lo,hi,b,it->left,end);
            std::rotate(b.begin(),b.begin()+1,b.end());
            std::rotate(w.begin(),w.begin()+1,w.end());
        }
    }
}
void enumerate(bool out) {
    int base=out?10:100,limit=base*modulus;
    std::vector<unsigned char> seen(prime_square);
    for(int a=0;a<prime_square;++a) {
        if(a && (a%prime==0 || seen[a])) continue;
        if(a) for(int h:subgroup) seen[I(a)*h%prime_square]=1;
        for(int c=0;c<slope_modulus;++c) {
            if(out && selected_slope>=0 && c!=selected_slope) continue;
            int word=a+c*prime_square;
            auto x=coordinates(word),v=read_digits(base,x,0);
            U key=0;for(int i=0;i<size;i++)key+=triple(v,i);
            std::vector<Event> events;
            events.reserve(size*base);
            for(int i=0;i<size;i++)for(int j=0;j<base;j++) {
                if(value(base,j)==value(base,(j+base-1)%base)) continue;
                I t=(I(j)*modulus-I(base)*x[i])%limit;
                if(t<0)t+=limit;
                if(t)events.push_back({int(t),i});
            }
            std::sort(events.begin(),events.end(),[](const Event&u,const Event&v){return u.offset<v.offset;});
            int start=0;
            for(const auto&e:events) {
                // Equal events yield no interval until every tied coordinate is updated.
                if(e.offset>start) handle(out,key,word,start,e.offset,v);
                int i=e.coordinate,j=(i+size-1)%size,k=(i+size-2)%size;
                key-=triple(v,i)+triple(v,j)+triple(v,k);
                v[i]=value(base,int((I(base)*x[i]+e.offset)/modulus));
                key+=triple(v,i)+triple(v,j)+triple(v,k);
                start=e.offset;
            }
            handle(out,key,word,start,limit,v);
        }
    }
}
int main(int argc,char**argv) {
    if(argc<5 || argc>6) return 1;
    prime=std::atoi(argv[1]);size=std::atoi(argv[2]);slope_modulus=std::atoi(argv[3]);depth=std::atoi(argv[4]);
    selected_slope=argc==6?std::atoi(argv[5]):-1;
    prime_square=prime*prime;modulus=prime_square*slope_modulus;
    if(prime<3||prime>1000||size<3||slope_modulus<1||size%slope_modulus||depth<1||depth>8||I(100)*modulus>2000000000) return 1;
    int phi=prime_square-prime;
    if(phi%size) return 1;
    for(int j=2;j<prime_square && subgroup.empty();j++) {
        if(j%prime==0)continue;
        int g=power_mod(j,phi/size,prime_square);
        Digits orbit{1};
        for(int x=g;x!=1;x=I(x)*g%prime_square)orbit.push_back(x);
        if(int(orbit.size())==size)subgroup=orbit;
    }
    if(subgroup.empty())return 1;
    for(int k=0;k<1000;k++)weights[k]=mix(k);
    depths.resize(depth+1);bloom.resize(1u<<18);
    outputs.reserve(I(10*phi+phi/size+10)*(selected_slope<0?slope_modulus:1));
    enumerate(true);
    std::sort(outputs.begin(),outputs.end(),[](const Record&a,const Record&b){return a.key<b.key;});
    for(const auto&r:outputs){U bit=r.key&((1u<<24)-1);bloom[bit/64]|=U(1)<<(bit%64);}
    enumerate(false);
    std::cout<<"p="<<prime<<" h="<<size<<" t="<<slope_modulus<<" output_slope="<<selected_slope
             <<" input_cells="<<input_cells<<" output_cells="<<output_cells<<" first_hits="<<first_hits<<" depths";
    for(int k=1;k<=depth;k++)std::cout<<" "<<depths[k];
    std::cout<<"\n";
}
