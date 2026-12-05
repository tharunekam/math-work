#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
using integer = std::int64_t;
struct Range { integer left, right; };
struct Record { u64 key; int residue, left; };
struct Block { Range range; std::vector<int> code; };
int modulus, local_modulus, slope_modulus, output_slope, group_size, max_depth;
integer input_hits_count = 0;
void check_input(u64 key, int residue, Range range);
std::vector<int> group;
std::vector<u64> mask;
std::vector<Record> output_hits;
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
    int u = a%local_modulus, c = a/local_modulus;
    for (int i=0;i<group_size;i++) out.push_back((integer(slope_modulus)*u*group[i]+integer(local_modulus)*c*i)%modulus);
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
void record(bool output,const std::vector<int>& v,int a,Range rr) {
    if(rr.left>=rr.right)return;
    u64 key=identifier(v);
    if(output){output_hits.push_back({key,a,int(rr.left)});return;}
    u64 ix=bitpos(key);
    if(mask[ix/64]&(u64(1)<<(ix%64)))check_input(key,a,rr);
}
void first_layer(int prime, bool output) {
    const int base = output ? 10 : 100;
    const int limit = base*modulus;
    std::vector<unsigned char> seen(local_modulus);
    for (int local=0;local<local_modulus;++local) {
        if(local && (local%prime==0||seen[local]))continue;
        if(local)for(int g:group)seen[integer(local)*g%local_modulus]=1;
        for(int slope=0;slope<slope_modulus;++slope){
        if(output && output_slope>=0 && slope!=output_slope)continue;
        int a=local+slope*local_modulus;
        auto c = coset(a);
        std::vector<std::pair<int,int>> events;
        std::vector<int> v(group_size);
        for (int j=0; j<group_size; ++j) {
            int z=c[j];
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
            record(output,v,a,{from,at});
            from=at; v[j]=value;
        }
        record(output,v,a,{from,limit});
        }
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
void check_input(u64 key,int residue,Range range) {
    auto j=std::lower_bound(output_hits.begin(),output_hits.end(),key,[](const Record&r,u64 k){return r.key<k;});
    if(j==output_hits.end()||j->key!=key)return;
    ++input_hits_count;
    auto a=coset(residue),v=profile(100,a,range.left,false);
    for(;j!=output_hits.end()&&j->key==key;++j){
        if(residue%local_modulus==0 && j->residue%local_modulus==0)continue;
        auto b=coset(j->residue),w=profile(10,b,j->left,true);
        int end=10*modulus;
        for(int s:b)end=std::min(end,j->left+modulus-int((integer(10)*s+j->left)%modulus));
        for(int k=0;k<(j->residue?group_size:1);++k){
            if(v==w)verify(1,10,a,range,b,{j->left,end});
            std::rotate(b.begin(),b.begin()+1,b.end());std::rotate(w.begin(),w.begin()+1,w.end());
        }
    }
}
int main(int argc,char**argv) {
    if(argc!=5 && argc!=6) return 1;
    int p=std::atoi(argv[1]); group_size=std::atoi(argv[2]); slope_modulus=std::atoi(argv[3]); max_depth=std::atoi(argv[4]); output_slope=argc==6?std::atoi(argv[5]):-1;
    if(p<3 || p>1000 || group_size<3 || max_depth<1 || max_depth>7) return 1;
    if(slope_modulus<1 || group_size%slope_modulus)return 1;
    local_modulus=p*p;modulus=local_modulus*slope_modulus; int phi=local_modulus-p;
    if(phi%group_size) return 1;
    for(int candidate=2;candidate<local_modulus && group.empty();++candidate) {
        if(candidate%p==0) continue;
        int g=power_mod(candidate,phi/group_size,local_modulus);
        std::vector<int> orbit{1};
        for (int z=g;z!=1;z=integer(z)*g%local_modulus) orbit.push_back(z);
        if(int(orbit.size())==group_size) group=orbit;
    }
    if(group.empty()) return 1;
    output_hits.reserve(integer(10*phi+phi/group_size+10)*(output_slope<0?slope_modulus:1));
    mask.resize(1u<<18);stages.resize(max_depth+1);
    first_layer(p,true);
    std::sort(output_hits.begin(),output_hits.end(),[](const Record&a,const Record&b){return a.key<b.key;});
    for(const auto&row:output_hits){u64 pos=bitpos(row.key);mask[pos/64]|=u64(1)<<(pos%64);}
    first_layer(p,false);
    std::cout<<"p="<<p<<" h="<<group_size<<" t="<<slope_modulus<<" output_slope="<<output_slope
             <<" compatible_initial_keys="<<input_hits_count<<" exact_depths";
    for(int k=1;k<=max_depth;k++)std::cout<<" "<<stages[k];
    std::cout<<"\n";
}
