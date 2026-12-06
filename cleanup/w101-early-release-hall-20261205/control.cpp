#define main fixed_search_main
#include "radius8-mrv.cpp"
#undef main
// Independent 4x4 cell reference, no bitboard corner or area screens.
bool ref(int shape,int unused){if(!unused)return shape==0;if(!shape)return false;int j=__builtin_ctz((unsigned)shape),x=j%4,y=j/4;for(int i=0;i<2;i++)if(unused>>i&1)for(int rot=0;rot<2;rot++){int w=i+1+rot,h=i+2-rot;if(x+w>4||y+h>4)continue;int m=0;for(int a=y;a<y+h;a++)for(int b=x;b<x+w;b++)m|=1<<(4*a+b);if((shape&m)==m&&ref(shape^m,unused^(1<<i)))return true;}return false;}
int main(){init(); int total=0,positive=0;for(auto [ox,oy]:vector<pair<int,int>>{{0,0},{62,20},{126,194},{194,194}})for(int s=0;s<(1<<16);s++)if(__builtin_popcount((unsigned)s)==8){Board b{};for(int j=0;j<16;j++)if(s>>j&1){int x=ox+j%4,y=oy+j/4;b[y][x/64]|=bit(x%64);}ans.clear();bool a=dfs(b,{1,2},3),r=ref(s,3);assert(a==r);total++;positive+=a;}cout<<"controls="<<total<<" positive="<<positive<<" mismatches=0\n";}
