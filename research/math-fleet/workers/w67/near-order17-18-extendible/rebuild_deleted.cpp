#include <array>
#include <cstdint>
#include <cstring>
// Reconstruct an indicated one-edge deletion and relabel it. Independent of
// the canonicalizer, the public degree oracle and the generating loop.
extern "C" int rebuild_deleted(int n,const unsigned char* source,unsigned edge,const unsigned char* pi,unsigned char* output){
 if(n<3||n>19)return -1;
 unsigned used=0;for(int v=0;v<n;++v){if(pi[v]>=n||(used&(1u<<pi[v])))return -2;used|=1u<<pi[v];}
 static thread_local int built=0;static thread_local unsigned short id[19][19][19];
 if(n!=built){unsigned key=0;for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k,++key)
     id[i][j][k]=id[i][k][j]=id[j][i][k]=id[j][k][i]=id[k][i][j]=id[k][j][i]=(unsigned short)key;
   built=n;}
 unsigned total=unsigned(n*(n-1)*(n-2)/6);
 if(edge>=total||!((source[edge>>3]>>(edge&7))&1))return -3;
 std::memset(output,0,(total+7)/8);int count=0;unsigned key=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k,++key)
   if(key!=edge&&((source[key>>3]>>(key&7))&1)){
    unsigned q=id[pi[i]][pi[j]][pi[k]];output[q>>3]|=(unsigned char)(1u<<(q&7));++count;
   }
 return count;
}
