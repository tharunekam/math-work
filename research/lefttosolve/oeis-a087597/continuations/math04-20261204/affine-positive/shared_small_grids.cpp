// Ordered local compatibility when the same supplier prime q occurs in each cyclic denominator.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

using U=std::uint64_t;
using Mask=std::uint32_t;
struct Profile {int a,ell;};
struct Pair {int input; Profile output;};
using Table=std::unordered_map<U,Mask>;

U modpow(U a,U n,U m){
    U v=1;
    while(n){if(n&1)v=v*a%m;a=a*a%m;n>>=1;}
    return v;
}

template<int p,int q> struct Test {
    static constexpr int m=q*q,D=p*m,k=p<8?p:8;
    using Digits=std::array<int,k>;
    Digits powers{};
    explicit Test(int order){
        const int g=modpow(10,order/p,m);
        powers[0]=1;
        for(int j=1;j<k;++j)powers[j]=(U)powers[j-1]*g%m;
    }
    static Profile next(Profile s){return {10*s.a%m,10*s.ell%p};}
    static U key(const Digits& v){
        U h=0;
        for(int j=1;j<k;++j)h=100*h+(v[j]-v[0]+100)%100;
        return h;
    }
    template<int width,typename Fn> bool phases(Profile s,Fn&& accept) const {
        constexpr int M=width==2?100:1000;
        Digits base{},rem{},threshold{},words{};
        for(int j=0;j<k;++j){
            const U r=(p*((U)s.a*powers[j]%m)+(s.ell*j%p)*m)%D;
            const U val=M*r;
            base[j]=val/D;
            rem[j]=val%D;
            threshold[j]=(D-rem[j])%D;
        }
        // At most k+1 right-continuous local phases; duplicate tests are harmless.
        for(int t=-1;t<k;++t){
            const int cut=t<0?0:threshold[t];
            for(int j=0;j<k;++j)words[j]=(base[j]+(rem[j]+cut>=D))%M;
            if(accept(words))return true;
        }
        return false;
    }
    Table inputs(const std::vector<Profile>& roots) const {
        Table all;
        for(unsigned i=0;i<roots.size();++i){
            phases<3>(roots[i],[&](Digits v){
                for(int c=0;c<1000;++c){
                    Digits delta{};
                    for(int j=0;j<k;++j){
                        const int w=(v[j]+c)%1000;
                        delta[j]=10*std::abs(w/100-(w/10)%10)+std::abs((w/10)%10-w%10);
                    }
                    all[key(delta)]|=Mask(1)<<i;
                }
                return false;
            });
        }
        return all;
    }
    Mask outputs(Profile s,const Table& all,Mask sought) const {
        Mask found=0;
        phases<2>(s,[&](const Digits& v){
            const auto it=all.find(key(v));
            if(it!=all.end())found|=it->second;
            return (found&sought)==sought;
        });
        return found&sought;
    }
    void run(int rounds) const {
        std::vector<unsigned char> visit(D);
        std::vector<Profile> roots;
        for(int a=1;a<m;++a)if(a%q)for(int ell=0;ell<p;++ell){
            if(visit[p*a+ell])continue;
            Profile u{a,ell};
            roots.push_back(u);
            do{visit[p*u.a+u.ell]=1;u=next(u);}while(u.a!=a||u.ell!=ell);
        }
        if(roots.size()>31)std::abort();
        std::vector<Profile> shifted=roots;
        const Mask full=(Mask(1)<<roots.size())-1;
        Table all=inputs(shifted);
        std::vector<Pair> pending;
        for(int a=1;a<m;++a)if(a%q)for(int ell=0;ell<p;++ell){
            Profile s{a,ell};
            const Mask selected=outputs(s,all,full);
            for(unsigned i=0;i<roots.size();++i)if(selected&(Mask(1)<<i))pending.push_back({(int)i,s});
        }
        std::vector<U> counts{pending.size()};
        for(int n=1;n<rounds&&!pending.empty();++n){
            for(Profile& x:shifted)x=next(x);
            all=inputs(shifted);
            std::vector<Pair> kept;
            for(Pair row:pending){
                row.output=next(row.output);
                if(outputs(row.output,all,Mask(1)<<row.input))kept.push_back(row);
            }
            pending.swap(kept);
            counts.push_back(pending.size());
        }
        std::cout<<"{\"p\":"<<p<<",\"supplier\":"<<q<<",\"ordered_grid_positions_used\":"<<k
                 <<",\"input_rotation_representatives\":"<<roots.size()<<",\"output_parameter_pairs\":"<<(U)p*q*(q-1)
                 <<",\"joint_representatives\":"<<(U)p*q*(q-1)*roots.size()<<",\"per_position_remaining\":[";
        bool comma=false;
        for(U count:counts){if(comma)std::cout<<',';comma=true;std::cout<<count;}
        std::cout<<"],\"maximum_positions_tested\":"<<rounds<<",\"surviving_parameters_at_final_position\":[";
        comma=false;
        for(auto row:pending){
            if(comma)std::cout<<',';comma=true;
            const auto orig=roots[row.input],cur=shifted[row.input];
            std::cout<<'['<<orig.a<<','<<orig.ell<<','<<cur.a<<','<<cur.ell<<','<<row.output.a<<','<<row.output.ell<<']';
        }
        std::cout<<"]}\n";
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    switch(std::atoi(argv[1])){
        case 7:Test<7,127>(5334).run(32);break;
        case 11:Test<11,23>(506).run(32);break;
        case 13:Test<13,599>(179101).run(32);break;
        case 23:Test<23,599>(179101).run(32);break;
        default:return 2;
    }
}
