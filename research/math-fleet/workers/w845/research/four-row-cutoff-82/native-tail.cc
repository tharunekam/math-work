#define main screening_main
#include "native-filter.cc"
#undef main
#include <fstream>
struct DeepCut{I q{};std::array<LL,M+1> bound{};};
struct Tail{
    Model model;
    std::array<std::vector<int>,M> slots;
    std::array<P,9> Q;
    std::array<I,M+1> radius{};
    std::vector<DeepCut> cuts;
    std::uint64_t nodes=0,cap;
    int terminalShift=0;
    W word;
    bool hit=false;
    void build(const W&r,const P&par){
        model.build(r,par);cuts.clear();radius={};
        for(int j=0;j<9;j++)Q[j]=prod(r,M-1,j);
        for(int l=M-1;l>=0;l--){int n=F+l+1;slots[l].clear();radius[l]=radius[l+1];
            for(int j=0;j<9;j++)if(n%(j+1)==0){slots[l].push_back(j);for(int i=l;i<M;i++)radius[l][i]+=std::abs(Q[j][i-l]);}}
    }
    bool fail(const I&b,int l,int rounds){
        for(auto it=cuts.rbegin();it!=cuts.rend();++it)if(std::abs(Model::dot(it->q,b))>it->bound[l])return true;
        if(!rounds)return false;
        auto e=model.white(b);std::vector<double>s(model.cols.size(),0);
        for(int it=0;it<rounds;it++)for(size_t j=0;j<model.cols.size();j++){
            const auto&c=model.cols[j];if(c.start<l)continue;double g=0;
            for(int i=c.start;i<M;i++)g+=c.w[i]*e[i];
            double h=std::max(-1.,std::min(1.,s[j]-g/c.norm))-s[j];
            if(h){s[j]+=h;for(int i=c.start;i<M;i++)e[i]+=h*c.w[i];}
        }
        D y{};double mx=0;
        for(int i=M-1;i>=l;i--){double x=e[i];for(int k=i+1;k<M;k++)x-=model.C[k][i]*y[k];
            y[i]=x/model.C[i][i];mx=std::max(mx,std::abs(y[i]));}
        if(mx<1e-15)return false;
        DeepCut t;
        for(int i=l;i<M;i++)t.q[i]=std::lround(1000*y[i]/mx);
        for(const auto&c:model.cols)t.bound[c.start]+=std::abs(Model::dot(t.q,c.v));
        for(int i=M-1;i>=0;i--)t.bound[i]+=t.bound[i+1];
        if(std::abs(Model::dot(t.q,b))<=t.bound[l])return false;
        cuts.push_back(t);if(cuts.size()>90)cuts.erase(cuts.begin());
        return true;
    }
    void rec(const I&b,int l){
        if(++nodes>cap||hit)return;
        if(l==M){hit=true;auto a=prod(word,H);a[H]+=terminalShift;
            for(int n=0;n<=H;n++)if(std::abs(a[n])>1)std::abort();
            std::cout<<"HIT";for(auto&s:word)std::cout<<" "<<s;std::cout<<std::endl;return;}
        for(int k=l;k<M;k++)if(std::abs(b[k])>radius[l][k]+1)return;
        if(fail(b,l,l%4==0?(l?8:40):0))return;
        int k=slots[l].size();for(int m=0;m<(1<<k);m++){
            int g=b[l]+2*__builtin_popcount(unsigned(m))-k;if(std::abs(g)>1)continue;
            I nb=b;nb[l]=0;
            for(int i=0;i<k;i++){int j=slots[l][i],s=(m>>i&1)?1:-1;word[j]+=s>0?'+':'-';
                for(int t=l+1;t<M;t++)nb[t]+=s*Q[j][t-l];}
            rec(nb,l+1);for(int j:slots[l])word[j].pop_back();if(hit||nodes>cap)return;
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)return 2;std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    Tail t;t.cap=std::stoull(argv[1]);std::ofstream pending(argv[2]);
    if(argc==4)t.terminalShift=std::stoi(argv[3]);
    P par{};par[0]=1;for(int w=1;w<=9;w++)for(int i=w;i<=H;i++)par[i]^=par[i-w];
    std::uint64_t count=0,closed=0,capped=0,vis=0;std::string line,last;
    while(std::getline(std::cin,line)){
        auto p=line.find('\t');std::istringstream in(line.substr(p+1));int unused;in>>unused;W r;for(auto&s:r)in>>s;
        auto tag=line.substr(0,p);if(last!=tag){t.build(r,par);last=tag;}
        auto a=prod(r,H);I b{};for(int i=0;i<M;i++)b[i]=a[F+i+1];b[M-1]+=t.terminalShift;
        t.word=r;t.nodes=0;t.rec(b,0);vis+=t.nodes;count++;
        if(t.hit)return 0;
        if(t.nodes>t.cap){capped++;pending<<line<<"\n"<<std::flush;}else closed++;
        if(count%100==0)std::cerr<<count<<" "<<closed<<" "<<capped<<" "<<vis<<"\n";
    }
    std::cerr<<"complete "<<count<<" "<<closed<<" "<<capped<<" "<<vis<<"\n";
}
