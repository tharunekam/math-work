// Search a fixed interval after changing at most k prime rows in a verified eligible set.
// If a branch is feasible, direct reconstruction checks every integer before emitting it.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
struct Row{int prime,original,assigned,privateCount=0; bool eligible=false,locked=false;};
struct Search{
    int left,length,k,firstAllowed;
    vector<Row> rows;
    vector<int> multiplicity,owner,firstLarge;
    set<int> holes;
    vector<set<int>> byPrivate;
    long long nodes=0,collisionNodes=0;
    int mod(int x,int p){return (x%p+p)%p;}
    template<class F> void each(int p,int a,F f){for(int x=mod(a-left,p);x<length;x+=p)f(x);}
    void adjust(int j,int inc){
        auto& row=rows[j];
        if(row.eligible && row.privateCount<k)byPrivate[row.privateCount].erase(j);
        row.privateCount+=inc;
        if(row.eligible && row.privateCount<k)byPrivate[row.privateCount].insert(j);
    }
    void change(int j,int a){
        auto& row=rows[j];
        each(row.prime,row.assigned,[&](int x){
            if(multiplicity[x]==1){adjust(j,-1);holes.insert(x);}
            owner[x]^=j;
            if(--multiplicity[x]==1)adjust(owner[x],1);
        });
        each(row.prime,a,[&](int x){
            if(multiplicity[x]==1)adjust(owner[x],-1);
            if(multiplicity[x]==0){adjust(j,1);holes.erase(x);}
            ++multiplicity[x];owner[x]^=j;
        });
        row.assigned=a;
    }
    bool visit(int r){
        ++nodes;
        if(holes.empty())return true;
        if(r==0)return false;
        vector<pair<int,int>> choices;
        if(int(holes.size())>r){
            ++collisionNodes;
            for(auto a=holes.begin();a!=holes.end();++a){
                for(auto b=next(a);b!=holes.end();++b){
                    int j=firstLarge[*b-*a];
                    if(j<0 || rows[j].locked || rows[j].privateCount>=r)continue;
                    choices.emplace_back(j,mod(left+*a,rows[j].prime));
                }
            }
            sort(choices.begin(),choices.end());
            choices.erase(unique(choices.begin(),choices.end()),choices.end());
        }else{
            int h=left+*holes.begin();
            for(int b=0;b<r;++b)for(int j:byPrivate[b])if(!rows[j].locked)
                choices.emplace_back(j,mod(h,rows[j].prime));
        }
        for(auto [j,a]:choices){
            auto& row=rows[j];
            assert(row.eligible && !row.locked && row.assigned!=a);
            row.locked=true;int old=row.assigned;change(j,a);
            if(visit(r-1))return true;
            change(j,old);row.locked=false;
        }
        return false;
    }
    bool solve(int l,int len,int cnt,int cutoff){
        left=l;length=len;k=cnt;firstAllowed=cutoff;
        assert(1LL*cutoff*cutoff>length);
        owner.assign(len,0);multiplicity.assign(len,0);firstLarge.assign(len,-1);
        byPrivate.resize(k);
        for(int j=0;j<int(rows.size());++j){
            auto& row=rows[j];
            each(row.prime,row.original,[&](int x){++multiplicity[x];owner[x]^=j;});
        }
        for(int x=0;x<len;++x){
            if(multiplicity[x]==0)holes.insert(x);
            if(multiplicity[x]==1)++rows[owner[x]].privateCount;
        }
        for(int j=0;j<int(rows.size());++j){
            auto& row=rows[j];
            // Each old private site needs a distinct changed partner throughout the final painting.
            if(row.prime<cutoff || row.privateCount>=k)continue;
            row.eligible=true;byPrivate[row.privateCount].insert(j);
            for(int d=row.prime;d<len;d+=row.prime){assert(firstLarge[d]==-1);firstLarge[d]=j;}
        }
        return visit(k);
    }
    void verify(){
        vector<bool> hit(length);
        int changed=0;
        for(const auto& row:rows){
            each(row.prime,row.assigned,[&](int x){hit[x]=true;});
            changed+=row.assigned!=row.original;
        }
        assert(changed<=k && find(hit.begin(),hit.end(),false)==hit.end());
    }
};
int main(int argc,char** argv){
    if(argc!=8){cerr<<"usage: search rows.txt window-left window-length k minimum-eligible-prime out.txt max-left\n";return 2;}
    int l=stoi(argv[2]),len=stoi(argv[3]),k=stoi(argv[4]),cutoff=stoi(argv[5]),maxLeft=stoi(argv[7]);
    vector<Row> rows;ifstream in(argv[1]);int p,a;
    while(in>>p>>a)rows.push_back({p,a,a});
    assert(rows.size()==10070 && rows.back().prime==105533);
    for(;l<=maxLeft;++l){
        Search s;s.rows=rows;
        bool ok=s.solve(l,len,k,cutoff);
        cout<<(ok?"FOUND":"NO")<<" left="<<l<<" length="<<len<<" changes="<<k<<" minPrime="<<cutoff
            <<" nodes="<<s.nodes<<" collision_nodes="<<s.collisionNodes<<endl;
        if(ok){
            s.verify();ofstream out(argv[6]);
            for(auto& row:s.rows)out<<row.prime<<" "<<row.assigned<<"\n";
            return 0;
        }
    }
}
