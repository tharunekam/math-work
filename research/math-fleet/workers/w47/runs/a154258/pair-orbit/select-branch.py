"""Create the alternate branching verifier from the existing sparse-cover.cpp.
Run: python select-branch.py sparse-cover.cpp > select.cpp
g++ -O3 -march=native select.cpp -o select && ./select 1500 145
Expected: parity 0 pairs 9216 nodes 357440 cover 0
          parity 1 pairs 9216 nodes 337860 cover 0
"""
import sys
s=open(sys.argv[1]).read()
a=s.index('bool search(')
b=s.index('\nint main',a)
s=s[:a]+'''bool search(const Bits&a,const vector<int>&pr){++nodes;int size=pc(a);if(!size)return true;int upper=0;vector<vector<int>> hs;vector<int> ms;for(int p:pr){int m=0;vector<int> h;h.reserve(masks[p].size());for(auto &b:masks[p]){int z=hit(a,b);m=max(m,z);h.push_back(z);}upper+=m;hs.push_back(move(h));ms.push_back(m);}if(upper<size)return false;int slack=upper-size,k=-1,best=INT_MAX;for(int i=0;i<(int)pr.size();i++){int c=count_if(hs[i].begin(),hs[i].end(),[&](int h){return h>=ms[i]-slack;});if(c<best||(c==best&&ms[i]>ms[k]))best=c,k=i;}int q=pr[k];auto &hits=hs[k];vector<int> rest;for(int p:pr)if(p!=q)rest.push_back(p);for(int j=0;j<(int)hits.size();j++){if(hits[j]<ms[k]-slack)continue;Bits left=a;for(auto [i,x]:masks[q][j].nz)left[i]&=~x;if(search(left,rest))return true;}return false;}'''+s[b:]
print(s,end='')
