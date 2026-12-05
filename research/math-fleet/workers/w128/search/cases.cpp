// Enumerate and record one plateau's disjoint left-prefix cases after prior verified rows.
#define FOUR_TERM_SEARCH_LIBRARY
#include "split.cpp"
#include <sstream>
struct Prefix {std::array<int,4> x{};};
void enumerate(const Search& base,int depth,int i,Prefix p,std::vector<Prefix>& jobs) {
    if(i>depth){jobs.push_back(p);return;}
    for(int x=p.x[i-1]+1; x<base.n-1; ++x) {
        if(base.n-1-x<base.span[base.k-i])continue;
        bool ok=true;
        for(int j=0;j<i;++j)if(x-p.x[j]<base.span[i-j+1])ok=false;
        if(ok){p.x[i]=x;enumerate(base,depth,i+1,p,jobs);}
    }
}
int main(int argc,char**argv) {
    if(argc!=6){std::cerr<<"cases completed-prior.tsv n proposed-upper shard-index shard-count\n";return 2;}
    int n=std::stoi(argv[2]),upper=std::stoi(argv[3]),shard=std::stoi(argv[4]),nc=std::stoi(argv[5]);
    if(n<2||n>MAX||shard<0||nc<1||shard>=nc)return 2;
    Row prior{};std::ifstream input(argv[1]);std::string line;
    std::getline(input,line);
    for(int i=1;i<n;++i){
        if(!std::getline(input,line))return 2;
        std::istringstream row(line);
        int id,val;U64 jobs,nodes,domains,counts,solutions;double seconds;std::string method,extra;
        if(!(row>>id>>val>>method>>jobs>>nodes>>domains>>counts>>solutions>>seconds)||row>>extra)return 2;
        if(id!=i||solutions||val<prior[i-1]||val>prior[i-1]+1||(i==1&&val!=1))return 2;
        if(method!=(val==prior[i-1]?"exhaustive":"deletion"))return 2;
        prior[i]=val;
    }
    if(upper!=prior[n-1])return 2;
    std::ostringstream previous;
    for(int i=1;i<n;++i){if(i>1)previous<<',';previous<<prior[i];}
    const std::string previous_bounds=previous.str();
    Search template_run(n,upper+1,prior,1);
    int depth=std::min(3,template_run.free_end-1);
    std::vector<Prefix> work;enumerate(template_run,depth,1,Prefix{},work);
    std::cout<<"n\tupper\tordinal\ttotal\tprefix\tprior_bounds\tnodes\tdomain_prunes\tcount_prunes\tcounterexamples\n";
    int failure=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(|:failure)
    for(int t=shard;t<static_cast<int>(work.size());t+=nc) {
        Search run=template_run;run.prefix=work[t].x;run.prefix_depth=depth;run.solve(bit(n-1));
        std::ostringstream out;
        out<<n<<'\t'<<upper<<'\t'<<t<<'\t'<<work.size()<<'\t';
        for(int j=1;j<=depth;++j){if(j>1)out<<',';out<<work[t].x[j];}
        out<<'\t'<<previous_bounds<<'\t'<<run.stats.nodes<<'\t'<<run.stats.ruled_by_domain<<'\t'<<run.stats.ruled_by_count<<'\t'<<run.stats.solutions;
        #pragma omp critical
        std::cout<<out.str()<<std::endl;
        failure|=run.stats.solutions!=0;
    }
    return failure;
}
