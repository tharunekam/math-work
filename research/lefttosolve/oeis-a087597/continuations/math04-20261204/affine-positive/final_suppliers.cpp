// At the exceptional joint maximum Q, check an isolated supplier and an optional smaller translated grid.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

using U=std::uint64_t;
struct Profile {int alpha, linear;};
struct Pair {int local; Profile output;};
using Table=std::unordered_map<U,U>;

U power(U a,U n,U m) {
    U v=1;
    while(n){if(n&1)v=v*a%m;a=a*a%m;n>>=1;}
    return v;
}

template<int period,int q,int translation> struct Test {
    static constexpr int m=q*q,D=translation*m,k=period<8?period:8;
    using Digits=std::array<int,k>;
    Digits powers{};
    explicit Test(int order) {
        const int g=power(10,order/period,m);
        powers[0]=1;
        for(int j=1;j<k;++j)powers[j]=(U)powers[j-1]*g%m;
    }
    static Profile next(Profile s) {return {10*s.alpha%m,10*s.linear%translation};}
    static int index(Profile s) {return translation*s.alpha+s.linear;}
    static U key(const Digits& v) {
        U h=0;
        for(int j=1;j<k;++j)h=100*h+(v[j]-v[0]+100)%100;
        return h;
    }
    template<int width,typename Fn> bool phases(Profile s,Fn&& accept) const {
        constexpr int M=width==2?100:1000;
        Digits base{},rem{},threshold{},words{};
        for(int j=0;j<k;++j){
            const U r=(translation*((U)s.alpha*powers[j]%m)+(s.linear*j%translation)*m)%D;
            const U val=M*r;
            base[j]=val/D; rem[j]=val%D; threshold[j]=(D-rem[j])%D;
        }
        for(int t=-1;t<k;++t){
            const int cut=t<0?0:threshold[t];
            for(int j=0;j<k;++j)words[j]=(base[j]+(rem[j]+cut>=D))%M;
            if(accept(words))return true;
        }
        return false;
    }
    Table inputs(const std::vector<Profile>& roots) const {
        Table all;
        for(unsigned i=0;i<roots.size();++i) {
            phases<3>(roots[i],[&](const Digits& v){
                for(int c=0;c<1000;++c){
                    Digits delta{};
                    for(int j=0;j<k;++j){
                        const int w=(v[j]+c)%1000;
                        delta[j]=10*std::abs(w/100-(w/10)%10)+std::abs((w/10)%10-w%10);
                    }
                    all[key(delta)]|=U(1)<<i;
                }
                return false;
            });
        }
        return all;
    }
    U outputs(Profile s,const Table& all,U sought) const {
        U found=0;
        phases<2>(s,[&](const Digits& v){
            const auto it=all.find(key(v));
            if(it!=all.end())found|=it->second;
            return (found&sought)==sought;
        });
        return found&sought;
    }
    static int category(Profile in,Profile out) {
        return !in.alpha?0:(!out.alpha?1:2);
    }
    void run(int rounds) const {
        using Counts=std::array<U,3>;
        std::vector<unsigned char> visit(D);
        std::vector<Profile> roots;
        for(int a=0;a<m;++a)if(a==0||a%q)for(int b=0;b<translation;++b) {
            Profile s{a,b};
            if(visit[index(s)])continue;
            roots.push_back(s);
            Profile x=s;
            do{visit[index(x)]=1;x=next(x);}while(index(x)!=index(s));
        }
        std::vector<Counts> counts(rounds+1);
        std::vector<std::array<int,6>> surviving;
        for(unsigned begin=0;begin<roots.size();begin+=63) {
            const int end=std::min<unsigned>(roots.size(),begin+63);
            std::vector<Profile> shifted(roots.begin()+begin,roots.begin()+end);
            U mixed_mask=0,full=(U(1)<<shifted.size())-1;
            for(unsigned i=0;i<shifted.size();++i)if(shifted[i].alpha)mixed_mask|=U(1)<<i;
            counts[0][0]+=(shifted.size()-__builtin_popcountll(mixed_mask))*(U)q*(q-1)*translation;
            counts[0][1]+=(U)__builtin_popcountll(mixed_mask)*translation;
            counts[0][2]+=(U)__builtin_popcountll(mixed_mask)*q*(q-1)*translation;
            Table all=inputs(shifted);
            std::vector<Pair> pending;
            for(int a=0;a<m;++a)if(a==0||a%q)for(int b=0;b<translation;++b) {
                Profile s{a,b};
                U hits=outputs(s,all,a?full:mixed_mask);
                while(hits){
                    int i=__builtin_ctzll(hits);
                    hits&=hits-1;
                    pending.push_back({i,s});
                    ++counts[1][category(shifted[i],s)];
                }
            }
            for(int j=2;j<=rounds&&!pending.empty();++j){
                for(auto& x:shifted)x=next(x);
                all=inputs(shifted);
                std::vector<Pair> kept;
                for(auto row:pending){
                    row.output=next(row.output);
                    if(outputs(row.output,all,U(1)<<row.local)){
                        kept.push_back(row);
                        ++counts[j][category(shifted[row.local],row.output)];
                    }
                }
                pending.swap(kept);
            }
            for(const auto& row:pending){
                auto x=roots[begin+row.local],cur=shifted[row.local];
                surviving.push_back({x.alpha,x.linear,cur.alpha,cur.linear,row.output.alpha,row.output.linear});
            }
        }
        std::cout<<"{\"supplier\":"<<q<<",\"orbit_size\":"<<period<<",\"allowed_translation_denominator\":"<<translation
                 <<",\"ordered_positions_used\":"<<k<<",\"input_representatives_including_supplier_absent\":"<<roots.size()
                 <<",\"category_order\":[\"output_only\",\"input_only\",\"shared\"],\"joint_representatives_and_per_shift_counts\":[";
        bool comma=false;
        for(auto c:counts){
            if(comma)std::cout<<',';
            comma=true;
            std::cout<<'['<<c[0]<<','<<c[1]<<','<<c[2]<<']';
            if(c[0]+c[1]+c[2]==0)break;
        }
        std::cout<<"],\"maximum_positions_tested\":"<<rounds<<",\"survivors\":[";
        comma=false;
        for(const auto& z:surviving){
            if(comma)std::cout<<',';
            comma=true;std::cout<<'[';
            for(int i=0;i<6;++i){if(i)std::cout<<',';std::cout<<z[i];}
            std::cout<<']';
        }
        std::cout<<"]}\n";
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    switch(std::atoi(argv[1])){
        case 31:Test<5,31,1>(465).run(16);break;
        case 487:Test<9,487,3>(486).run(16);break;
        default:return 2;
    }
}
