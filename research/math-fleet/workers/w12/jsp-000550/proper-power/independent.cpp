// Independent exact terminal enumeration: no modular pruning.
// Read k a b cap lines; enumerate all nonnegative earlier starts allowed
// by the proved doubled-center bound, merging two increasing product streams.
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
using boost::multiprecision::cpp_int;
using namespace std;
int main(){long long k,a,b,cap;
 while(cin>>k>>a>>b>>cap){
   const long long N=(cap-k-1)/2;
   cpp_int left=1;for(long long j=1;j<=k;j++)left*=j;
   cpp_int right=left;long long m=0;
   cout<<k<<" "<<a<<" "<<b<<" "<<cap<<" :";
   for(long long n=0;n<=N;n++){
     cpp_int target=left*b;
     while(right*a<target){right*=m+k+1;right/=m+1;++m;}
     if(right*a==target){if(m<=n)return 1;cout<<" "<<2*n+k+1<<","<<2*m+k+1;}
     left*=n+k+1;left/=n+1;
   }
   cout<<" ; "<<N+1<<" earlier starts\n";
 }
}
