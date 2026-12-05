// Independent zero-phase replay using pair sums including doubles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Search {
    array<array<int,2>,16> options;
    array<uint64_t,17> counts{};
    array<int,16> chosen{};
    array<bool,503> used{};
    vector<int> best;
    void visit(int pos,int size) {
        if(pos==16) {
            counts[size]++;
            if(size>(int)best.size())best=vector<int>(chosen.begin(),chosen.begin()+size);
            return;
        }
        visit(pos+1,size);
        for(int x: options[pos]){
            if(used[2*x])continue;
            bool valid=true;
            for(int i=0;i<size;i++)if(used[x+chosen[i]]){valid=false;break;}
            if(!valid)continue;
            used[2*x]=true;
            for(int i=0;i<size;i++)used[x+chosen[i]]=true;
            chosen[size]=x;
            visit(pos+1,size+1);
            used[2*x]=false;
            for(int i=0;i<size;i++)used[x+chosen[i]]=false;
        }
    }
};
int multiply(int a,int b) {
    int z=0;
    while(b){
        if(b&1)z^=a;
        b>>=1;a<<=1;if(a&64)a^=67;
    }
    return z;
}
int main(){
    vector<int> D,E;int x=1;
    for(int k=0;k<63;k++){
        int qth=x;
        for(int i=0;i<3;i++)qth=multiply(qth,qth);
        if((x^qth)==1){D.push_back(k);E.push_back((5*k)%63);}
        x=multiply(x,2);
    }
    assert(x==1 && D.size()==8);
    string order="DDEE";
    do {
        Search s{};
        int idx=0;
        for(char c: {'D','E'})for(int k:(c=='D'?D:E)){
            int j=0;
            for(int w=0;w<4;w++)if(order[w]==c)s.options[idx][j++]=63*w+k;
            assert(j==2);idx++;
        }
        s.visit(0,0);
        cout<<order;
        for(auto n:s.counts)cout<<" "<<n;
        cout<<endl;
        sort(s.best.begin(),s.best.end());
        cerr<<order;
        for(int y:s.best)cerr<<" "<<y;
        cerr<<endl;
    } while(next_permutation(order.begin(),order.end()));
}
