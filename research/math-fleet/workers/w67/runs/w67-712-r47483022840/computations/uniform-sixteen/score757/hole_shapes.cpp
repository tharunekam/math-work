#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <vector>
#include <map>
using namespace std;
using Shape=array<unsigned char,16>;
Shape canonical(Shape const& s,int n){
    int edges[8]{},colour[8]{};for(int j=0;j<16;j++)for(int h=0;h<n;h++)if(s[j]&(1<<h))edges[h]|=1<<j;
    while(true){
        vector<vector<int>> signatures(n);for(int h=0;h<n;h++){
            signatures[h].push_back(colour[h]);
            vector<int> info;
            for(int l=0;l<n;l++)if(h!=l)info.push_back(4*colour[l]+popcount(unsigned(edges[h]&edges[l])));
            sort(info.begin(),info.end());signatures[h].insert(signatures[h].end(),info.begin(),info.end());
        }
        auto sorted=signatures;sort(sorted.begin(),sorted.end());sorted.erase(unique(sorted.begin(),sorted.end()),sorted.end());
        bool changed=false;for(int h=0;h<n;h++){
            int c=lower_bound(sorted.begin(),sorted.end(),signatures[h])-sorted.begin();
            changed|=c!=colour[h];colour[h]=c;
        }if(!changed)break;
    }
    vector<vector<int>> groups(n);for(int h=0;h<n;h++)groups[colour[h]].push_back(h);
    groups.erase(remove_if(groups.begin(),groups.end(),[](auto const &g){return g.empty();}),groups.end());
    Shape best;best.fill(255);int remap[8]{};
    auto go=[&](auto&& self,int group,int base)->void{
        if(group==int(groups.size())){
            Shape r{};for(int j=0;j<16;j++)for(int h=0;h<n;h++)if(s[j]&(1<<h))r[j]|=1<<remap[h];
            sort(r.begin(),r.end());best=min(best,r);return;
        }
        auto perm=groups[group];
        do{for(int j=0;j<int(perm.size());j++)remap[perm[j]]=base+j;
            self(self,group+1,base+perm.size());
        }while(next_permutation(perm.begin(),perm.end()));
    };go(go,0,0);
    return best;
}
int main(int argc,char** argv){if(argc!=2)return 2;int n=stoi(argv[1]);if(n<1||n>7)return 2;set<Shape> lab,unlab;int x;
    while(cin>>x){Shape s{};s[0]=x;for(int j=1;j<16;j++){cin>>x;s[j]=x;}
        for(int i=0;i<16;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
            if(s[i]&s[j]&s[k])continue;
            auto t=s;
            t[i]|=1<<(n-1);t[j]|=1<<(n-1);t[k]|=1<<(n-1);sort(t.begin(),t.end());lab.insert(t);
        }
    }
    cerr<<"extensions "<<lab.size()<<"\n";for(auto const&s:lab)unlab.insert(canonical(s,n));
    cerr<<"total "<<unlab.size()<<"\n";for(auto const&s:unlab){for(int j=0;j<16;j++)cout<<int(s[j])<<(j==15?'\n':' ');}
    cout.flush();return !cout;
}
