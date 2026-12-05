#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
using integer = std::int64_t;
struct Range { integer left, right; };
struct Record { u64 key; int residue; Range range; };
struct Block { Range range; std::vector<int> code; };
int modulus, group_size, max_depth;
std::vector<int> group;
std::vector<u64> allowed, mask;
std::vector<Record> input_hits, output_hits;
std::vector<integer> stages;

int power_mod(int a, int k, int m) {
    integer result = 1;
    while (k) {
        if (k & 1) result = result * a % m;
        a = integer(a) * a % m;
        k /= 2;
    }
    return int(result);
}
std::vector<int> coset(int a) {
    std::vector<int> out;
    for (int h : group) out.push_back(integer(a) * h % modulus);
    return out;
}
int edge(integer value) {
    return std::abs(int(value / 10 % 10) - int(value % 10));
}
int rotation(const std::vector<int>& a) {
    // Booth's minimum-rotation algorithm, comparing the decimal digit strings directly.
    int i = 0, j = 1, k = 0;
    while (i < group_size && j < group_size && k < group_size) {
        int x = a[(i+k)%group_size], y = a[(j+k)%group_size];
        if (x == y) { ++k; continue; }
        if (x > y) { i += k+1; if (i == j) ++i; }
        else { j += k+1; if (i == j) ++j; }
        k = 0;
    }
    return std::min(i,j) % group_size;
}
u64 identifier(const std::vector<int>& a) {
    int i = rotation(a);
    u64 value = 1;
    for (int k=0; k<std::min(17,group_size); ++k) {
        value = 10*value + a[i];
        if (++i == group_size) i = 0;
    }
    return value;
}
u64 bitpos(u64 x) {
    x ^= x >> 29; x *= 0x9e3779b97f4a7c15ULL; x ^= x >> 32;
    return x & ((1u<<24)-1);
}
void record(bool output, int pass, const std::vector<int>& v, int a, Range rr) {
    u64 key = identifier(v);
    if (pass == 0) { allowed.push_back(key); return; }
    u64 b = bitpos(key);
    if (!(mask[b/64] & (u64(1)<<(b%64)))) return;
    if (!std::binary_search(allowed.begin(),allowed.end(),key)) return;
    (output ? output_hits : input_hits).push_back({key,a,rr});
}
void first_layer(int prime, bool output, int pass) {
    const int base = output ? 10 : 100;
    const int limit = base*modulus;
    std::vector<unsigned char> seen(modulus);
    for (int a=1; a<modulus; ++a) {
        if (a % prime == 0 || seen[a]) continue;
        auto c = coset(a);
        std::vector<std::pair<int,int>> events;
        std::vector<int> v(group_size);
        for (int j=0; j<group_size; ++j) {
            int z=c[j]; seen[z]=1;
            int v0=(base*z)/modulus;
            v[j]=output?v0:edge(v0);
            for (int digit=0; digit<base; ++digit) {
                int at=(digit*modulus-base*z)%limit;
                if (at<0) at+=limit;
                if (at) events.emplace_back(at,j);
            }
        }
        std::sort(events.begin(),events.end());
        int from=0;
        for (auto [at,j] : events) {
            int d=((base*c[j]+at)/modulus)%base;
            int value=output?d:edge(d);
            if (value==v[j]) continue;
            record(output,pass,v,a,{from,at});
            from=at; v[j]=value;
        }
        record(output,pass,v,a,{from,limit});
    }
    if (output) {
        for(int j=0;j<10;++j) record(true,pass,std::vector<int>(group_size,j),0,{j*modulus,(j+1)*modulus});
    }
}
std::vector<int> profile(integer base, const std::vector<int>& c, integer offset, bool output) {
    std::vector<int> result;
    for (int x:c) {
        integer v=(base*x+offset)/modulus;
        result.push_back(output?int(v%10):edge(v));
    }
    return result;
}
std::vector<Block> refine(integer base,const std::vector<int>& c, Range rr, bool output) {
    // Integer translate offsets at the next *longer decimal prefix*, not forward phase iteration.
    integer lo=10*rr.left, hi=10*rr.right;
    std::vector<integer> cuts{lo,hi};
    for (int x:c) {
        integer start=base*x+lo;
        integer next=lo+modulus-start%modulus;
        for (integer t=next;t<hi;t+=modulus) cuts.push_back(t);
    }
    std::sort(cuts.begin(),cuts.end());
    cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
    std::vector<Block> result;
    for (std::size_t i=1;i<cuts.size();++i)
        result.push_back({{cuts[i-1],cuts[i]},profile(base,c,cuts[i-1],output)});
    return result;
}
void verify(int depth,integer base,const std::vector<int>& a,Range x,const std::vector<int>& b,Range y) {
    ++stages[depth];
    if (depth==max_depth) return;
    auto in=refine(100*base,a,x,false);
    auto out=refine(10*base,b,y,true);
    for(const Block& z:in) for(const Block& w:out)
        if(z.code==w.code) verify(depth+1,10*base,a,z.range,b,w.range);
}
void rebuild_filter() {
    std::sort(allowed.begin(),allowed.end());
    allowed.erase(std::unique(allowed.begin(),allowed.end()),allowed.end());
    mask.assign(1u<<18,0);
    for(u64 key:allowed){u64 p=bitpos(key);mask[p/64]|=u64(1)<<(p%64);}
}
int main(int argc,char**argv) {
    if(argc!=4) return 1;
    int p=std::atoi(argv[1]); group_size=std::atoi(argv[2]); max_depth=std::atoi(argv[3]);
    if(p<3 || p>1000 || group_size<3 || max_depth<1 || max_depth>7) return 1;
    modulus=p*p; int phi=modulus-p;
    if(phi%group_size) return 1;
    for(int candidate=2;candidate<modulus && group.empty();++candidate) {
        if(candidate%p==0) continue;
        int g=power_mod(candidate,phi/group_size,modulus);
        std::vector<int> orbit{1};
        for (int z=g;z!=1;z=integer(z)*g%modulus) orbit.push_back(z);
        if(int(orbit.size())==group_size) group=orbit;
    }
    if(group.empty()) return 1;
    allowed.reserve(10*phi+phi/group_size+10);
    first_layer(p,true,0); rebuild_filter();
    first_layer(p,false,1);
    std::vector<u64> selected;
    for(const auto& row:input_hits) selected.push_back(row.key);
    allowed.swap(selected);std::vector<u64>().swap(selected);rebuild_filter();
    first_layer(p,true,2);
    std::sort(output_hits.begin(),output_hits.end(),[](const Record& a,const Record& b){return a.key<b.key;});
    stages.resize(max_depth+1);
    for(const auto& x:input_hits){
        auto a=coset(x.residue), v=profile(100,a,x.range.left,false);
        auto j=std::lower_bound(output_hits.begin(),output_hits.end(),x.key,[](const Record& r,u64 key){return r.key<key;});
        for(;j!=output_hits.end()&&j->key==x.key;++j){
            auto b=coset(j->residue), w=profile(10,b,j->range.left,true);
            for(int k=0;k<(j->residue?group_size:1);++k){
                if(v==w) verify(1,10,a,x.range,b,j->range);
                std::rotate(b.begin(),b.begin()+1,b.end());std::rotate(w.begin(),w.begin()+1,w.end());
            }
        }
    }
    std::cout<<"p="<<p<<" h="<<group_size<<" input_partial_necklaces="<<input_hits.size()
             <<" selected_output_cells="<<output_hits.size()<<" exact_depths";
    for(int k=1;k<=max_depth;k++)std::cout<<" "<<stages[k];
    std::cout<<"\n";
}
