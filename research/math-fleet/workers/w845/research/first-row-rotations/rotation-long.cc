#include "rough-gate.hpp"
#include <map>

struct LongRotation {
    Gate gate;
    int span,arcs,max_found=0;
    std::uint64_t visits=0,proposals=0,cell_count=0;
    std::unordered_map<U,U> legal;
    using Item=std::pair<U,U>;
    std::map<std::vector<int>,std::vector<Item>> early;
    int left[N+1]{},right[N+1]{};
    Coef signs{},goal{};
    Log host{},target{};
    std::string witness;
    LongRotation(int horizon,int count):span(horizon),arcs(count){
        Coef v{};Log z{}; targets(1,v,z,0,0);
        if(legal.size()!=524288) std::abort();
    }
    void targets(int n,Coef&a,Log&v,U hash,U signs_word){
        U old=0;for(int j=1;j<n;j++) old-=U(a[j])*v[n-j];
        for(int s=-gate.parity[n];s<=gate.parity[n];s+=2){
            a[n]=s;v[n]=old+U(n)*U(s);
            U next=gate.rough[n]?Gate::combine(hash,v[n]):hash;
            U bits=signs_word|(U(s<0)<<(n-1));
            if(n==43)legal.emplace(next,bits);else targets(n+1,a,v,next,bits);
        }
    }
    void consider(U w,std::vector<Item>& out){
        ++proposals;if(!gate.pass(w))return;
        auto it=legal.find(gate.word_hash(w,43));if(it==legal.end()) std::abort();
        out.emplace_back(w,it->second);
    }
    const std::vector<Item>& catalogue(const std::vector<int>& order){
        auto [it,fresh]=early.try_emplace(order);auto &v=it->second;if(!fresh)return v;
        U p[44]={};for(int i=0;i<43;i++)p[i+1]=p[i]|(U(1)<<(order[i]-1));
        auto add=[&](U w){consider(w,v);consider(p[43]^w,v);};
        add(0);
        for(int j=1;j<43;j++)for(int i=0;i<j;i++)add(p[i]^p[j]);
        if(arcs==2)for(int l=3;l<43;l++)for(int k=2;k<l;k++)
            for(int j=1;j<k;j++)for(int i=0;i<j;i++)add(p[i]^p[j]^p[k]^p[l]);
        return v;
    }
    void search(int n,int switches){
        visits++;
        U h=0,t=0;for(int i=1;i<n;i++){h-=U(signs[i])*host[n-i];t-=U(goal[i])*target[n-i];}
        int a=signs[left[n]],b=signs[right[n]];
        for(int s:{-1,1}){
            int next=switches+(a!=s)+(b!=s)-(a!=b);
            if(next>2*arcs)continue;
            signs[n]=s;host[n]=h+U(n)*U(s);
            for(int z=-gate.parity[n];z<=gate.parity[n];z+=2){
                goal[n]=z;target[n]=t+U(n)*U(z);
                if(gate.rough[n]&&target[n]!=host[n])continue;
                if(n>max_found){
                    max_found=n;witness.clear();
                    for(int k=1;k<=n;k++)witness+=signs[k]>0?'+':'-';
                }
                if(n<span&&max_found<span)search(n+1,next);
                if(max_found==span)return;
            }
        }
    }
    void cell(int a,int b){
        std::map<int,int> sorted;
        for(int j=1;j<=43;j++)sorted.emplace((a*j)%b,j);
        std::vector<int> order;for(auto [z,j]:sorted)order.push_back(j);
        for(int j=44;j<=span;j++){
            auto r=sorted.lower_bound((a*j)%b);
            right[j]=(r==sorted.end()?sorted.begin():r)->second;
            left[j]=(r==sorted.begin()?sorted.rbegin()->second:std::prev(r)->second);
            sorted.emplace((a*j)%b,j);
        }
        ++cell_count;
        for(auto [w,z]:catalogue(order)){
            int switches=0;
            for(int q=0;q<43;q++)switches+=((w>>(order[q]-1))^(w>>(order[(q+1)%43]-1)))&1;
            for(int j=1;j<=43;j++){
                signs[j]=w>>(j-1)&1?-1:1;
                goal[j]=gate.parity[j]*(z>>(j-1)&1?-1:1);
                U h=U(j)*U(signs[j]),t=U(j)*U(goal[j]);
                for(int k=1;k<j;k++){h-=U(signs[k])*host[j-k];t-=U(goal[k])*target[j-k];}
                host[j]=h;target[j]=t;
                if(gate.rough[j]&&h!=t)std::abort();
            }
            max_found=std::max(max_found,43);
            search(44,switches);if(max_found==span)return;
        }
    }
};
int main(int argc,char**argv){
    if(argc<3)return 2;int n=atoi(argv[1]),count=atoi(argv[2]);
    if(n<44||n>N||count<1||count>2)return 2;
    int lower=argc>3?atoi(argv[3]):0,upper=argc>4?atoi(argv[4]):1000000;
    std::vector<std::pair<int,int>> f;
    for(int d=1;d<=n;d++)for(int a=0;a<=d;a++)if(std::gcd(a,d)==1)f.emplace_back(a,d);
    std::sort(f.begin(),f.end(),[](auto x,auto y){return x.first*y.second<y.first*x.second;});
    LongRotation r(n,count);for(int j=std::max(1,lower+1);j<int(f.size())&&j<=upper&&r.max_found<n;j++){
        r.cell(f[j-1].first+f[j].first,f[j-1].second+f[j].second);
        if(j%50==0)std::cerr<<j<<" "<<r.visits<<" "<<r.max_found<<"\n"<<std::flush;
    }
    std::cout<<"span "<<n<<" arcs "<<count<<" visited_cells "<<r.cell_count<<" total_cells "<<f.size()-1
             <<" proposals "<<r.proposals<<" visits "<<r.visits<<" max "<<r.max_found<<"\n"<<r.witness<<"\n";
}
