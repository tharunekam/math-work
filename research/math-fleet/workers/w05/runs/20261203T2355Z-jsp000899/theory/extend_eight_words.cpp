#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;

struct Screen {
    vector<unsigned char> allowed=vector<unsigned char>(9765625);
    array<array<int,8>,8> color{};
    array<long long,9> visited{},kept{},completed{};
    vector<string> roots;
    vector<int> rootIds;
    ostream* out=nullptr;
    int maxSize=8,rootId=0;

    void set(int i,int j,int a){color[i][j]=color[j][i]=a;}
    bool allowedFive(const array<int,5>& sites) const {
        int code=0,mask=0;
        for(int a=0;a<5;++a)for(int b=a+1;b<5;++b){
            const int c=color[sites[a]][sites[b]];
            code=code*5+c;mask|=1<<c;
        }
        return mask==31 || allowed[code];
    }
    bool fifthChecks(int j,int n) const {
        for(int a=0;a<j;++a)for(int b=a+1;b<j;++b)for(int c=b+1;c<j;++c)
            if(!allowedFive({a,b,c,j,n}))return false;
        return true;
    }
    void allowWord(const string& s){
        int ptr=0;
        for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)set(i,j,s[ptr++]-'0');
        array<int,5> p{0,1,2,3,4};
        do{
            array<int,5> cmap{0,1,2,3,4};
            do{
                int code=0;
                for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)code=code*5+cmap[color[p[i]][p[j]]];
                allowed[code]=1;
            }while(next_permutation(cmap.begin(),cmap.end()));
        }while(next_permutation(p.begin(),p.end()));
    }
    bool places(int n,int q) const {
        // Some nontrivial cut by residue classes is required after normalizing
        // this subconfiguration by its own minimum-valuation difference.
        for(int m=1;m<31;++m){
            array<int,8> part{};int blocks=0;bool ok=true;
            for(int i=0;i<n && ok;++i){
                int same=-1;
                for(int j=0;j<i;++j)
                    if(m>>color[i][j]&1){
                        if(same>=0 && same!=part[j]){ok=false;break;}
                        same=part[j];
                    }
                if(!ok)break;
                if(same<0){
                    if(blocks==q){ok=false;break;}
                    same=blocks++;
                }
                for(int j=0;j<i;++j)
                    if((part[j]==same)!=bool(m>>color[i][j]&1)){ok=false;break;}
                part[i]=same;
            }
            if(ok && blocks>=2)return true;
        }
        return false;
    }
    bool local(int n) const{
        int lower=2*(8-n);int all=0;
        for(int i=0;i<n;++i){
            array<int,5> counts{};
            for(int j=0;j<n;++j)if(i!=j){++counts[color[i][j]];all|=1<<color[i][j];}
            for(int value:counts)lower+=value*(value-1)/2;
            for(int extra=n;extra<8;++extra){
                auto k=min_element(counts.begin(),counts.end());lower+=*k;++*k;
            }
        }
        if(lower>24 || (n>=7 && all!=31))return false;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
            int apices=0;
            for(int p=0;p<n;++p)if(p!=i && p!=j && color[p][i]==color[p][j] && ++apices>2)return false;
        }
        return places(n,3)&&places(n,4);
    }
    string encode(int n) const {
        string s;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)s+=char('0'+color[i][j]);
        return s;
    }
    void add(int n,int j){
        if(j==n){
            ++visited[n+1];
            if(!local(n+1))return;
            ++kept[n+1];
            if(n+1==maxSize){
                ++completed[n+1];
                if(out)*out<<rootId<<" "<<encode(n+1)<<"\n";
                return;
            }
            add(n+1,0);
            return;
        }
        for(int c=0;c<5;++c){
            set(n,j,c);
            if(j<3 || fifthChecks(j,n))add(n,j+1);
        }
    }
};
int main(int argc,char**argv){
    if(argc<4)return 1;
    Screen s;ifstream in(argv[1]);int id;string word;
    while(in>>id>>word){s.rootIds.push_back(id);s.roots.push_back(word);s.allowWord(word);}
    s.maxSize=stoi(argv[2]);int selected=stoi(argv[3]);
    ofstream out;if(argc>4){out.open(argv[4]);s.out=&out;}
    for(int k=0;k<(int)s.roots.size();++k){
        s.rootId=s.rootIds[k];if(selected>=0 && s.rootId!=selected)continue;
        int p=0;for(int i=0;i<5;++i)for(int j=i+1;j<5;++j)s.set(i,j,s.roots[k][p++]-'0');
        s.visited={};s.kept={};s.completed={};s.add(5,0);
        cout<<s.rootId;
        for(int i=6;i<=s.maxSize;++i)cout<<" "<<s.visited[i]<<","<<s.kept[i];
        cout<<endl;
    }
}
