#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <algorithm>
using namespace std;
constexpr int M=3129357, U=16274;
int power(int x,int n){
    int64_t a=x,s=1;
    for(;n;n/=2,a=a*a%M) if(n%2) s=s*a%M;
    return int(s);
}
int main(){
    assert(power(25,495)==1 && power(9,496)==9);
    for(int q:{3,5,11}) assert(power(25,495/q)!=1 && power(9,495/q+1)!=9);
    const array<int,3> u={1,4,1},v={1,1,4};
    array<vector<int>,3> sets;
    vector<char> squares(U+1);
    for(int i=0;i*i<=U;i++) for(int j=i;i*i+j*j<=U;j++) squares[i*i+j*j]=1;
    for(int h=0;h<3;h++){
        set<int> residues;
        for(int b=0;b<496;b++){int x=power(9,b); for(int d=0;d<495;d++) residues.insert((u[h]*x+v[h]*power(25,d))%M);}
        sets[h]=vector<int>(residues.begin(),residues.end());
        cout<<"shape "<<h<<" residues "<<sets[h].size()<<"\n";
    }
    vector<uint16_t> first(M);
    array<int,3> firstZero={0,0,0}; int possible=0,fail=0;
    for(int t=1;t<=U;t++){
        bool winningGap=false;
        for(int h=0;h<3;h++){
            if(t%8!=(h?2:5)) continue;
            const auto& s=sets[h];
            int inv=(1783397-t+M)%M;
            if(binary_search(s.begin(),s.end(),inv)) winningGap=true;
            if(squares[t]) continue;
            if(!firstZero[h] && binary_search(s.begin(),s.end(),(M-t)%M)) firstZero[h]=t;
            for(int z:s){int res=z+t;if(res>=M)res-=M;if(!first[res])first[res]=t;}
        }
        if(t<=14818 && winningGap){possible++;if(!squares[t])fail++;}
    }
    map<int,int> tally;
    for(auto t:first) ++tally[t]; assert(tally.count(0)==0);
    auto it=tally.rbegin(); cout<<"max_gap "<<it->first<<" count "<<it->second<<" class ";
    for(int i=0;i<M;i++) if(first[i]==it->first) cout<<i<<" ";
    ++it; cout<<"\nnext_gap "<<it->first<<" count "<<it->second<<"\n";
    cout<<"winning_gaps "<<possible<<" failures "<<fail<<"\n";
    cout<<"class_zero_shape_gaps "<<firstZero[0]<<" "<<firstZero[1]<<" "<<firstZero[2]<<"\n";
    for(auto [t,n]:tally) cout<<"distribution "<<t<<" "<<n<<"\n";
}
