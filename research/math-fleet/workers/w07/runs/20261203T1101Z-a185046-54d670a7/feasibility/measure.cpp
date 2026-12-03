#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

using namespace std;
using Word = uint64_t;
constexpr int maxIndex=2500000, maxP=20000, trialThreshold=25000;

int main(int argc,char** argv) {
  assert(argc==2); string dir=argv[1]; auto start=chrono::steady_clock::now();
  vector<int> divisors;vector<bool> primes(2000001,true);primes[0]=primes[1]=false;
  for(int n=2;n<int(primes.size());++n)if(primes[n]){
    divisors.push_back(n);
    if(1LL*n*n<int(primes.size())) for(int k=n*n;k<int(primes.size());k+=n)primes[k]=false;
  }
  vector<unsigned short> witness(maxIndex+1,0);
  for(int c=1;c*c*c<=2*maxIndex+1;c+=2)witness[(c*c*c-1)/2]=1;
  vector<int> pending,next;
  for(int i=0;i<=maxIndex;++i)if(!witness[i])pending.push_back(i);
  const int required=pending.size(); int nonempty=0,lastP=0;Word qmax=0,maxM=0;vector<Word> allQ;allQ.reserve(required);
  ofstream stats(dir+"/by-prime.tsv");stats<<"p\tnew\tremaining\tunique_q_bound\tmethod\n";
  auto isPrime=[&](Word q){
    if(q<primes.size())return bool(primes[q]);
    for(int d:divisors){
      if(Word(d)*d>q)return true;
      if(q%d==0)return false;
    }
    abort();
  };
  for(int p:divisors){
    if(p>maxP || pending.empty())break;
    if(p==2)continue;
    Word r=(Word(p)*p*p-1)/2;
    Word lowQ=r>maxIndex?r-maxIndex:0;
    bool dense=pending.size()>trialThreshold;
    vector<bool> window;
    if(dense) {
      window.assign(r-lowQ+1,true);
      if(lowQ<=1)for(Word v=lowQ;v<=1;++v)window[v-lowQ]=false;
      for(int d:divisors){
        if(Word(d)*d>r)break;
        Word first=max(Word(d)*d, ((lowQ+d-1)/d)*d);
        for(Word v=first;v<=r;v+=d)window[v-lowQ]=false;
      }
    }
    int added=0;next.clear();
    for(int i:pending){
      if(Word(i)+2<=r){
        Word q=r-i;
        if(dense?bool(window[q-lowQ]):isPrime(q)){
          witness[i]=p;++added;allQ.push_back(q);
          if(q>qmax){qmax=q;maxM=2*Word(i)+1;} continue;
        }
      }
      next.push_back(i);
    }
    if(added){++nonempty;lastP=p;}
    pending.swap(next);
    stats<<p<<'\t'<<added<<'\t'<<pending.size()<<'\t'<<qmax<<'\t'<<(dense?"segmented":"trial")<<'\n';
  }
  stats.close();
  sort(allQ.begin(),allQ.end());auto end=unique(allQ.begin(),allQ.end());
  cout<<"required "<<required<<" covered "<<required-pending.size()<<" remaining "<<pending.size()<<" used_p "<<nonempty<<" largest_p "<<lastP<<" largest_q "<<qmax<<" at_m "<<maxM<<" unique_q "<<(end-allQ.begin())<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
  if(pending.size())cout<<"first_missing_m "<<2*pending.front()+1<<"\n";
  ofstream tail(dir+"/sparse-tail.tsv");tail<<"m\tp\tq\n";
  vector<int> cuts={173,199,229,251,277,307,347,397,449,503,601,701,809,907,1009,1201,1501,1753,2003,2503,3001,3503,4001,5003,6007,7001,8009};for(int cut:cuts){
    int count=0;for(int i=0;i<=maxIndex;++i)count+=witness[i]>cut || !witness[i];
    cout<<"after "<<cut<<" pending "<<count<<"\n";
  }
  for(int i=0;i<=maxIndex;++i)if(witness[i]>503){
    Word p=witness[i];Word q=(p*p*p-1)/2-i;tail<<2*i+1<<'\t'<<p<<'\t'<<q<<'\n';
  }
}
