// Count the concrete branches of the ordinary Lean "halves" checker at an exact initial state.
#include <cstdint>
#include <iostream>
#include <array>
#include <bit>
#include <string>
using U=unsigned __int128;using W=std::uint64_t;
W count=0,leaves=0,cross=0;
int available(int n,U mask){return n-std::popcount(W(mask)&((W(1)<<n)-1));}
void finish(int n,U l,U b,int k){
 cross++;if(n==0){if(k==0&&!(b&1))leaves++;return;}if(k==0){if(!((b>>n)&1))leaves++;return;}if(available(n,b)<k)return;
 finish(n-1,l<<1,b>>1,k);if(!(b&1))finish(n-1,(l<<1)|2,(b|l)>>1,k-1);
}
void boundary(U l,U b,int y){
 U mids=0;for(int j=0;j<23;j++)if((l>>(46-2*j))&1)mids|=U(1)<<j;finish(46,l,b|mids,y-1);
}
void left(int n,U l,U b,int k,int y){
 count++;if(n==0){if(k==0)boundary(l,b,y);return;}if(k==0){boundary(l<<n,b>>n,y);return;}if(available(n,b)<k)return;
 left(n-1,l<<1,b>>1,k,y);if(!(b&1))left(n-1,(l<<1)|2,(b|l)>>1,k-1,y);
}
int main(int argc,char** argv){for(auto [x,y]:{std::pair{16,13},std::pair{15,14}}){count=cross=leaves=0;left(45,2,0,x-1,y);std::cout<<x<<' '<<y<<" left="<<count<<" right="<<cross<<" accepted="<<leaves<<"\n";}}
