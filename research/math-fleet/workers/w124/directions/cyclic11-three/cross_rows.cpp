#include "marginals.hpp"
#include <limits>

using Vec=std::array<int,3>;
struct Domain {short vector;short shape;};
struct Exhaust {
    Lift lift;
    Alternative alternate;
    std::vector<Vec> vectors{{0,0,0}};
    std::vector<std::uint16_t> delta;
    std::array<int,6> assigned{};
    std::array<std::uint64_t,7> reached{};
    std::uint64_t partial_rejected=0;
    int n=0,left=-1,right=-1,first_shape;
    Exhaust(const Profile& p,std::string output,int shape):lift(p,std::move(output)),first_shape(shape){
        for(int a=1;a<11;a++)for(int b=1;b<11;b++)if(a!=b)vectors.push_back({0,a,b});
        n=vectors.size();delta.resize(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            Mask seen=0;for(int k=0;k<3;k++)seen|=bit(mod(vectors[j][k]-vectors[i][k]));
            delta[i*n+j]=__builtin_popcount(seen)==3?full^seen:0;
        }
        // Choose the tightest pair as measured over all 120 distinct masks
        // from four normalized transversal differences (including zero).
        double best=1e10;
        for(auto& pair:lift.pairs){
            std::uint64_t good=0;
            for(Mask target=0;target<=full;target++){
                if((target&1)||__builtin_popcount(target)!=8)continue;
                alternate.prepare(pair,target);good+=std::count(pair.adjacency[target].begin(),pair.adjacency[target].end(),1);
            }
            double density=double(good)/(pair.ni*pair.nj);if(density<best){best=density;left=pair.i;right=pair.j;}
        }
    }
    Mask pairmask(int i,int x,int j,int y)const{return i<j?delta[x*n+y]:delta[y*n+x];}
    void done(){
        for(int i=0;i<6;i++)for(int k=0;k<3;k++)lift.trans[k][i]=vectors[assigned[i]][k];
        for(int q=0;q<15;q++){
            auto& p=lift.pairs[q];
            lift.goal[q]=delta[assigned[p.i]*n+assigned[p.j]];
        }
        ++lift.shape_cliques;
    }
    void visit(const std::array<std::vector<Domain>,6>& domains,Mask unknown){
        ++reached[6-__builtin_popcount(unknown)];
        if(!unknown){done();return;}
        int var=-1,best=20000;
        for(int i=0;i<6;i++)if(unknown&bit(i)){
            int weight=0;
            weight=domains[i].size();
            if(weight<best){var=i;best=weight;}
        }
        if(!best)return;
        if(var<0)throw std::logic_error("no selected variable");
        unknown^=bit(var);
        for(auto choice:domains[var]){
            int s=choice.shape;
            assigned[var]=choice.vector;lift.selected[var]=s;
            const Mask known=63^unknown;
            if(__builtin_popcount(known)>=3){
                for(int q=0;q<15;q++){
                    const auto& pair=lift.pairs[q];
                    if((known&bit(pair.i))&&(known&bit(pair.j)))lift.goal[q]=delta[assigned[pair.i]*n+assigned[pair.j]];
                }
                if(!alternate.supports(lift,known,known==63)){++partial_rejected;continue;}
            }
            bool viable=true;
            std::array<std::vector<Domain>,6> remaining;
            for(int j=0;j<6;j++)if(unknown&bit(j)){
                auto& pair=lift.pairs[lift.index[var][j]];
                for(auto d:domains[j]){
                    Mask target=pairmask(var,choice.vector,j,d.vector);
                    if(!target)continue;
                    if(var<j?pair.allowed(target,s,d.shape):pair.allowed(target,d.shape,s))remaining[j].push_back(d);
                }
                if(remaining[j].empty()){viable=false;break;}
            }
            if(viable)visit(remaining,unknown);
        }
    }
    void run(const Vec& first,int q,int type){
        int v=std::find(vectors.begin(),vectors.end(),first)-vectors.begin();
        if(v==n)throw std::logic_error("first representative");
        std::array<std::vector<Domain>,6> domains;
        for(int j=0;j<6;j++){
            const short width=lift.shapes[j].size();
            if(j==left){for(short s=0;s<width;s++)if(first_shape==-1||s==first_shape)domains[j].push_back({0,s});continue;}
            if(j==right){for(short s=0;s<width;s++)domains[j].push_back({static_cast<short>(v),s});continue;}
            for(short k=1;k<n;k++)if(delta[v*n+k])for(short s=0;s<width;s++)domains[j].push_back({k,s});
        }
        visit(domains,63);
        std::cout<<"{\"quotient\":"<<q<<",\"transversal_type\":"<<type<<",\"first_pair\":["<<left<<","<<right
                 <<"],\"first_shape\":"<<first_shape<<",\"nodes_by_depth\":[";
        for(int k=0;k<=6;k++)std::cout<<(k?",":"")<<reached[k];
        std::cout<<"],\"partial_row_rejections\":"<<partial_rejected<<",\"shape_cliques\":"<<lift.shape_cliques<<",\"offset_nodes\":"<<lift.offset_nodes
                 <<",\"full_locally_supported_rows\":"<<lift.shape_cliques<<"}"<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    int n,m;if(!(std::cin>>n>>m))return 2;
    std::vector<Profile> p(n);std::vector<Vec> t(m);
    for(auto& mat:p)for(auto& col:mat)for(int& x:col)std::cin>>x;
    for(auto& row:t)for(int& x:row)std::cin>>x;
    int q=std::stoi(argv[1]),type=std::stoi(argv[2]),s=std::stoi(argv[3]);
    if(q<0||q>=n||type<0||type>=m||s < -1||s>=120)return 2;
    Exhaust run(p[q],argv[4],s);run.run(t[type],q,type);
}
