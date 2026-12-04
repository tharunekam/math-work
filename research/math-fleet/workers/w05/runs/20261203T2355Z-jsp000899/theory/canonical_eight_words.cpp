#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Matrix=array<array<int,8>,8>;

struct Canon {
    Matrix m{};array<int,8> order{},ranks{};array<int,5> rename{};string best;
    void permuteWithin(int i){
        if(i==8){
            string s;
            for(int p=0;p<8;++p)for(int q=p+1;q<8;++q)s+=char('0'+rename[m[order[p]][order[q]]]);
            if(best.empty()||s<best)best=s;
            return;
        }
        int j=i+1;while(j<8 && ranks[order[i]]==ranks[order[j]])++j;
        sort(order.begin()+i,order.begin()+j);
        do{permuteWithin(j);}while(next_permutation(order.begin()+i,order.begin()+j));
    }
    string run(const string& s){
        best.clear();
        array<array<int,8>,5> sig{};int k=0;
        for(int i=0;i<8;++i)for(int j=i+1;j<8;++j){
            int a=s[k++]-'0';m[i][j]=m[j][i]=a;
            ++sig[a][i];++sig[a][j];
        }
        for(auto& a:sig)sort(a.begin(),a.end());
        array<int,5> labels{0,1,2,3,4};
        do{
            bool accept=true;
            for(int i=1;i<5;++i)if(sig[labels[i]]<sig[labels[i-1]]){accept=false;break;}
            if(!accept)continue;
            for(int i=0;i<5;++i)rename[labels[i]]=i;
            ranks={};iota(order.begin(),order.end(),0);
            for(int round=0;round<8;++round){
                array<array<int,8>,8> signatures{};
                for(int i=0;i<8;++i){
                    signatures[i][0]=ranks[i];
                    int ptr=1;for(int j=0;j<8;++j)if(i!=j)signatures[i][ptr++]=8*rename[m[i][j]]+ranks[j];
                    sort(signatures[i].begin()+1,signatures[i].end());
                }
                sort(order.begin(),order.end(),[&](int a,int b){return signatures[a]<signatures[b];});
                array<int,8> fresh{};
                for(int i=1;i<8;++i)fresh[order[i]]=fresh[order[i-1]]+(signatures[order[i]]!=signatures[order[i-1]]);
                if(fresh==ranks)break;
                ranks=fresh;
            }
            permuteWithin(0);
        }while(next_permutation(labels.begin(),labels.end()));
        return best;
    }
};
int main(int argc,char**argv){
    if(argc<3)return 1;
    ifstream in(argv[1]);ofstream out(argv[2]);string s;int root;Canon c;
    map<string,int> shapes;
    while(in>>root>>s)++shapes[c.run(s)];
    for(const auto& [k,count]:shapes)out<<k<<" "<<count<<"\n";
    cout<<shapes.size()<<" canonical words"<<endl;
}
