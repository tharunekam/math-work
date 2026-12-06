// Compile with c++ -O2 -std=c++17 verify_uniform_regular_segments.cpp -o verify_segments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Weights = std::vector<Int>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

bool edge(int index, int u, int v) {
    if (u > v) std::swap(u, v);
    if (u == v) return false;
    int core = 3 * index - 1;
    if (v < core) return index <= v - u && v - u <= 2 * index - 1;
    if (u < core) return v-core < 6 && (v-core) % 3 == u/index;
    u -= core;
    v -= core;
    if (v < 6) return v-u == 1 || v-u == 5;
    return (u==6 && v==7) || (u<6 && v==6+u%2);
}

Weights capacities(int i, Int a, Int b) {
    int core = 3*i-1;
    Weights w(core+8);
    for (int v=0; v<core; ++v)
        w[v] = a+b*((v==0 || v==2*i-1) ? 1 : 3);
    for (int j=0; j<6; ++j) w[core+j]=a+b*(3*i-2-(j%3==2));
    w[core+6]=w[core+7]=a+b;
    return w;
}

Int energy(int i, const Weights& x) {
    Int e=0;
    for (int u=0; u<int(x.size()); ++u)
        for (int v=u+1; v<int(x.size()); ++v)
            if (edge(i,u,v)) e+=x[u]*x[v];
    return e;
}

void verify_policy(int i, Int a, Int b) {
    auto w=capacities(i,a,b);
    Int total=std::accumulate(w.begin(),w.end(),Int(0));
    require(total==(3*i+7)*a+(27*i-19)*b,"total");
    Int k=i-3,h=a+(3*i-2)*b,l=a+(3*i-3)*b,c=a+3*b,x=a+b;
    if (a==0) {
        for (int u=0; u<int(w.size()); ++u) {
            Int degree=0;
            for (int v=0; v<int(w.size()); ++v) if (edge(i,u,v)) degree+=w[v];
            require(degree==(9*i-6)*b,"regular degree");
        }
    }
    Weights y(w.size(),0);
    Int left=total;
    auto take=[&](int v) {y[v]=std::min(2*w[v],left);left-=y[v];};
    int n=3*i-1;
    Int expected=-1;
    if ((i-1)*a<=(3*i-5)*b) {
        for (int j=i;j<2*i;++j) take(j);
        for (int j:{0,3,2,5}) take(n+j);
        expected=2*h*((i+3)*a+(9*i-7)*b);
        Int polynomial=(9*k*k+69*k+94)*a*a+(81*k*k+318*k+310)*a*b+(27*k+64)*b*b;
        require(4*polynomial==4*total*total-54*expected,"matching identity");
    } else if (i==2) {
        for (int j=i;j<2*i;++j) take(j);
        for (int j:{0,2,3,5,6}) take(n+j);
        expected=8*h*l+2*(h+l)*(a-b);
        require(4*(7*a*a+19*a*b+118*b*b)==4*total*total-54*expected,"small index identity");
    } else {
        for (int j:{2,5,6,7}) take(n+j);
        for (int j=0;j<2*i;++j) take(j);
        Int R=(i-1)*a+(9*i-7)*b; // 2r
        Int t=R%(2*c); // 2c times the fractional part
        Int eightUpper=8*(x*x+2*l*x)+R*R+2*(c-4*b)*R+c*c;
        Int eightExact=eightUpper-c*c+t*(2*c-t);
        require(eightExact%2==0,"half-unit energy");
        expected=eightExact/2;
        Int positive=(9*k*k+222*k+133)*a*a+(162*k*k+1164*k+1186)*a*b+(729*k*k+2862*k+2605)*b*b;
        require(2*positive==8*total*total-54*eightUpper,"core identity");
    }
    require(left==0 && std::accumulate(y.begin(),y.end(),Int(0))==total,"half mass");
    for (int j=0;j<int(w.size());++j) require(0<=y[j] && y[j]<=2*w[j],"capacity");
    require(energy(i,y)==expected && 54*expected<4*total*total,"physical cost");
}

// Gray-code subset traversal maintains the neighbor mass at every possible pivot.
// The score recorded here is twice the energy in original integer capacity units.
std::pair<Int,Int> exact_regular(int i) {
    auto w=capacities(i,0,1);
    int n=int(w.size());
    std::vector<std::vector<int>> neighbors(n);
    for (int u=0;u<n;++u) for (int v=0;v<n;++v)
        if (edge(i,u,v)) neighbors[u].push_back(v);
    Int total=std::accumulate(w.begin(),w.end(),Int(0)),mass=0,edges=0;
    Int best=INT64_MAX,occurrences=0;
    Weights deg(n);
    unsigned mask=0;
    for (unsigned step=0;step<(1u<<n);++step) {
        if (step) {
            int u=__builtin_ctz(step);
            mask ^= 1u<<u;
            Int dw=(mask&(1u<<u)) ? w[u] : -w[u];
            edges+=dw*deg[u]; mass+=dw;
            for (int v:neighbors[u]) deg[v]+=dw;
        }
        Int residual=total-2*mass;
        if (residual<0) continue;
        for (unsigned empty=((1u<<n)-1)^mask;empty;empty&=empty-1) {
            int p=__builtin_ctz(empty);
            if(residual>2*w[p])continue;
            Int score=2*edges+residual*deg[p];
            if(score<best){best=score;occurrences=0;}
            if(score==best)++occurrences;
        }
    }
    return {best,occurrences};
}

int main() {
    int policies=0;
    for (int i=2;i<=54;++i) for(Int a:{0,1,2,3,5,13}) for(Int b:{0,1,2,3,7,19}) {
        if(a+b){verify_policy(i,a,b);++policies;}
    }
    for (int i=2;i<=54;++i) { // Both sides of the exact switching parameter.
        for (int delta:{-1,0,1}) {verify_policy(i,3*i-5+delta,i-1);++policies;}
    }
    std::array<Int,4> expected{44,140,290,494};
    std::cout<<"{\"physical_checks\":"<<policies<<",\"regular_minima\":[";
    for(int i=2;i<=5;++i){
        auto [z,count]=exact_regular(i);
        require(z==expected[i-2],"exhaustive exact minimum");
        Int t=27*i-19,den=2*t*t,g=std::gcd(z,den);
        if(i!=2)std::cout<<",";
        std::cout<<"{\"index\":"<<i<<",\"fraction\":["<<z/g<<","<<den/g<<"],\"minimizing_mask_pivots\":"<<count<<"}";
    }
    std::cout<<"]}\n";
}
