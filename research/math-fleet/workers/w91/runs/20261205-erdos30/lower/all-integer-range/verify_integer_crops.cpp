// Construct the whole Bose ruler from q+1 projective directions and test dense crops.
#define main fifth_phase_program_main
#include "verify_fifth_phases.cpp"
#undef main
#include <numeric>
#include <sstream>

struct Crop { U q = 0, dilation = 0, start = 0; W width = 0; };

static std::vector<U> logarithmic_ruler(const Row& r) {
    const U q = r.q, order = q-1;
    Field field(r.p,r.k,q);
    require(field.install(r.h),"invalid base field presentation");
    Extension e{field,r.t,r.n};
    const W period = W(q)*q-1;
    require(e.primitive(period, factors(period)), "generator lacks full order");
    require(e.xpower(q+1)==Pair(r.n,0),"norm mismatch");
    std::vector<U> log(q,q);
    U value=1;
    for (U i=0;i<order;++i) {
        require(value && log[value]==q,"norm repeats before full base-field cycle");
        log[value]=i;
        value=field.mul(value,r.n);
    }
    std::vector<U> marks;
    marks.reserve(q);
    U u=field.add(1,1), v=r.t;
    for (U j=0;j<=q;++j) {
        if (u) {
            require(log[u]<order,"trace not indexed in norm table");
            const U k=(order-log[u])%order;
            marks.push_back(U(j+W(q+1)*k));
        }
        const U next=field.sub(field.mul(r.t,v),field.mul(r.n,u));
        u=v;
        v=next;
    }
    require(marks.size()==q,"trace-one line has wrong size");
    return marks;
}

static void evaluate(std::vector<U> marks, U q, U a, U lower, std::vector<Crop>& best) {
    const W period=W(q)*q-1;
    require(std::gcd(W(a),period)==1,"dilation is not invertible");
    if (a!=1) for (auto& x:marks) x=U(W(x)*a % period);
    std::sort(marks.begin(),marks.end());
    require(std::adjacent_find(marks.begin(),marks.end())==marks.end(),"repeated Bose mark");
    for (U m=lower;m<=q;++m) {
        if (best[m].q) continue;
        const W goal=W(m-1)*(m-1)-5;
        const U distance=q-m+1;
        for (U i=0;i<q;++i) {
            const U end=i+distance;
            const W finish=W(marks[end<q?end:end-q])+(end<q?0:period);
            const W width=period-(finish-marks[i])+1;
            if (width<=goal) {best[m]={q,a,marks[end<q?end:end-q],width};break;}
        }
    }
}

int main(int argc,char**argv) {
    try {
        require(argc==5 || argc==6,"usage: crop LIMIT TRIALS phase-rows output-csv [seed-csv]");
        const U limit=std::stoul(argv[1]), trials=std::stoul(argv[2]);
        require(limit<=65536 && limit>=7 && trials>0,"range or trial count invalid");
        const auto orders=prime_powers(limit);
        std::ifstream input(argv[3]);require(bool(input),"cannot read phase data");
        std::ofstream out(argv[4]);require(bool(out),"cannot write crops");
        std::vector<Crop> best(limit+1);
        if(argc==6) {
            std::ifstream seed(argv[5]); std::string line;
            require(bool(std::getline(seed,line)) && line=="m,q,dilation,start,width","invalid seed header");
            while(std::getline(seed,line)) {
                std::replace(line.begin(),line.end(),',',' ');
                std::istringstream in(line); U m; Crop b{};std::string extra;
                require(bool(in>>m>>b.q>>b.dilation>>b.start>>b.width) && !(in>>extra) && m>=7 && m<=b.q && b.q<=limit && !best[m].q,"invalid seed crop");
                best[m]=b;
            }
        }
        U previous=6, used=0;
        for (const auto order:orders) {
            Row r{};
            require(bool(input>>r.q>>r.p>>r.k>>r.h>>r.t>>r.n>>r.u>>r.v),"truncated phase data");
            require(r.q==order.q && r.p==order.p && r.k==order.k,"prime-power enumeration mismatch");
            const U lower=previous+1;
            previous=r.q;
            if(std::all_of(best.begin()+lower,best.begin()+r.q+1,[](Crop b){return b.q!=0;})) continue;
            const auto marks=logarithmic_ruler(r);
            const W period=W(r.q)*r.q-1;
            std::mt19937_64 rng(101ULL+r.q+(argc==6 ? 65537ULL*trials : 0));
            for (U i=0;i<trials;++i) {
                bool outstanding=false;
                for (U m=lower;m<=r.q;++m) if (!best[m].q) {outstanding=true;break;}
                if (!outstanding) break;
                U dilation=1;
                if (i) do {dilation=1+U(rng()%(period-1));} while (std::gcd(W(dilation),period)!=1);
                evaluate(marks,r.q,dilation,lower,best);
                ++used;
            }
        }
        out<<"m,q,dilation,start,width\n";
        U good=0,first=0,holes=0;
        for (U m=7;m<=previous;++m) {
            const auto b=best[m];
            if (b.q) {++good;out<<m<<','<<b.q<<','<<b.dilation<<','<<b.start<<','<<b.width<<'\n';}
            else {if(!first) first=m; if(holes++<100) std::cerr<<m<<' ';}
        }
        if(holes) std::cerr<<'\n';
        out.close();require(bool(out),"failed writing crops");
        std::cout<<"{\"last\":"<<previous<<",\"tested_dilations\":"<<used<<",\"certified\":"<<good
                 <<",\"first_uncertified\":"<<first<<",\"uncertified\":"<<holes<<"}\n";
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
