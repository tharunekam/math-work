// Exhaust small edit balls around the Q6/Q7 witnesses. A star change depends on its center and neighboring stars only.
#define STAR_EMBED
#include "joint_search.cpp"
#undef main
#include <iomanip>
struct Edit {int d,v;Bits bit,cover;};
Graph gbase,graph_state;
std::vector<int> bad_stars;
std::vector<Edit> edits;
std::map<Bits,std::vector<int>> last_cover;
Bits all_bad;
uint64_t leaves,covered,positive,star_stable,full_witness,uncert_pairs;
unsigned deg[128]={};int total_edges,corner_sum;
bool star_is_opt(const Graph& g,int v){
    int init=0;for(int d=0;d<n;++d)if(has(g,v,d))init|=1<<d;
    auto choices=star_choices(g,v);Score actual={-1,0},best={-1,0};
    for(auto [k,c,s]:choices){Score x={k,-c};best=std::max(best,x);if(s==unsigned(init))actual=x;}
    return actual==best;
}
void collect(int first,int left,Bits cov){
    if(left){
        auto choose=[&](int j){auto e=edits[j];int v=e.v,w=v^(1<<e.d);
            int change=(graph_state[e.d]&e.bit)?-1:1;
            int dc=change==1?int(deg[v]+deg[w]):2-int(deg[v]+deg[w]);graph_state[e.d]^=e.bit;
            total_edges+=change;corner_sum+=dc;deg[v]+=change;deg[w]+=change;
            collect(j+1,left-1,cov|e.cover);
            deg[v]-=change;deg[w]-=change;corner_sum-=dc;total_edges-=change;graph_state[e.d]^=e.bit;
        };
        if(left==1 && cov!=all_bad){
            Bits missing=all_bad^cov;auto [it,inserted]=last_cover.try_emplace(missing);
            if(inserted)for(int j=0;j<int(edits.size());++j)if((edits[j].cover&missing)==missing)it->second.push_back(j);
            auto &list=it->second;for(auto k=std::lower_bound(list.begin(),list.end(),first);k!=list.end();++k)choose(*k);
        } else for(int j=first;j<=int(edits.size())-left;++j)choose(j);
        return;
    }
    ++leaves;if(cov!=all_bad)return;++covered;
    int D=corner_sum-(n-1)*total_edges+n*(n-1)*N/8;if(D<=0||!valid(graph_state))return;++positive;
    if(score(graph_state)!=Score(total_edges,-D))std::abort();
    for(int v:bad_stars)if(!star_is_opt(graph_state,v))return;
    for(int v=0;v<N;++v)if(!star_is_opt(graph_state,v))return;
    ++star_stable;print_result(graph_state,"star_stable");bool exact=true;
    for(int i=0;i<n;++i)for(int j=0;j<i;++j){PairSearch p(graph_state,i,j);Graph h{};
        if(!p.best(graph_state,h,false)){exact=false;continue;}if(score(h)>score(graph_state))return;}
    if(exact){++full_witness;print_result(graph_state,"WITNESS");}else ++uncert_pairs;
}
int main(int argc,char**argv){
    n=argc>1?std::atoi(argv[1]):6;N=1<<n;int k=argc>2?std::atoi(argv[2]):3;
    if(n==6)gbase=q6seed();else if(n==7)gbase={0xb67bebe17ebeb16b,0xe31dbebb27d7e73d,0x9edb7977eb6b7bd6,0xf7f6673cd764edfb,0xe51b69cdda9627ce,0x98f7ebdef93cfb9b,0xb669799669969669};else return 2;
    graph_state=gbase;
    for(int v=0;v<N;++v){if(!star_is_opt(gbase,v))bad_stars.push_back(v);for(int d=0;d<n;++d)deg[v]+=has(gbase,v,d);corner_sum+=deg[v]*(deg[v]-1)/2;}
    all_bad=(Bits(1)<<bad_stars.size())-1;total_edges=score(gbase).first;
    for(int d=0;d<n;++d)for(int v=0;v<N;++v)if(!(v&(1<<d))){Bits cover=0;for(size_t i=0;i<bad_stars.size();++i){int x=bad_stars[i];if(bitcount(x^v)<=1||bitcount(x^(v^(1<<d)))<=1)cover|=Bits(1)<<i;}edits.push_back({d,v,edge_bit(v,d),cover});}
    std::cout<<"n "<<n<<" initial unstable stars "<<bad_stars.size()<<" edit radius "<<k<<std::endl;
    for(int r=0;r<=k;++r){leaves=covered=positive=star_stable=full_witness=uncert_pairs=0;collect(0,r,0);
        uint64_t total=1;for(int j=1;j<=r;++j)total=total*(edits.size()+1-j)/j;
        std::cout<<"distance "<<r<<" all "<<total<<" cover "<<covered<<" valid_positive_after_cover "<<positive<<" star_stable "<<star_stable<<" joint_witness "<<full_witness<<" unresolved_joint "<<uncert_pairs<<std::endl;}
}
