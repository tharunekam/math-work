#define main lifting_driver
#include "modular.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 gen(984963);
 for(int m:{256,512,1024,2048,4096,8192,16384}){
  mod=m;int yes=0,no=0;
  for(int k=0;k<250;k++){
   Base b{1,1,1,1,1};for(int i=1;i<5;i++)b[i]=2*(gen()%(m/2))+1;
   int count=0;
   for(int code=1;code<16807;code++){
    int z=code,first=0,g=0,largest=0,sum=0,dot=0;
    for(int i=0;i<5;i++){int a=z%7-3;z/=7;if(!first)first=a;g=gcd(g,abs(a));largest=max(largest,abs(a));dot+=a*b[i];sum+=a;}
    if(first>0&&g==1&&largest>=2&&sum%2==0&&(dot&(m-1))==0)if(++count==2)break;
   }
   bool pred=two_small_rows(b);if(pred!=(count>=2))return 2;pred?yes++:no++;
  }
  cout<<"modulus="<<mod<<" agreement=250 yes="<<yes<<" no="<<no<<endl;
 }
 return 0;
}
