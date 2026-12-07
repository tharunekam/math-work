#include <bits/stdc++.h>

using namespace std;using u64=uint64_t;
int main(int argc,char**argv){int lim=argc>1?stoi(argv[1]):65536;vector<int> primes;for(int p=3;p<=139;p+=2){bool ok=true;for(int q=3;q*q<=p;q+=2)if(p%q==0)ok=false;if(ok)primes.push_back(p);}
 vector<vector<char>> sq;for(int p:primes){vector<char> a(p);for(int j=0;j<p;j++)a[j*j%p]=1;sq.push_back(a);}
 u64 models=0,survivors=0; string line; auto residue=[](const string &s,int p){int v=0;for(char c:s)v=(v*10+(c-48))%p;return v;};
 while(getline(cin,line)){istringstream in(line);string sa,sb;in>>sa>>sb;models++;vector<vector<u64>> masks;vector<int> offsets(primes.size(),1);
  for(size_t i=0;i<primes.size();i++){const int p=primes[i],u=residue(sa,p),v=residue(sb,p),w=(u+v)%p;vector<char> ok(p);for(int j=0;j<p;j++)ok[j]=sq[i][((1+u*j)%p)*((1+v*j)%p)%p*((1+w*j)%p)%p];u64 m=0;for(int j=0;j<64;j++)if(ok[j%p])m|=u64(1)<<j;vector<u64> mrow(p);
   for(int j=0;j<p;j++){mrow[j]=m;m=(m>>1)|(u64(ok[(j+64)%p])<<63);}masks.push_back(move(mrow));}
  cout<<models;
  for(int start=1;start<=lim;start+=64){u64 m=~u64(0);for(size_t i=0;i<primes.size()&&m;i++)m&=masks[i][start%primes[i]];while(m){int b0=__builtin_ctzll(m);m&=m-1;u64 n=start+b0;if(n>(u64)lim)continue;survivors++;cout<<' '<<n;}}
  cout<<'\n';
 }cerr<<"models "<<models<<" survivors "<<survivors;cerr<<"\n";}
