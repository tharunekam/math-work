#define main original_main
#include "radius11-ac.cpp"
#undef main
int main(int argc,char**argv){
 assert(argc==7); int r=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]),t=stoi(argv[4]),lo=stoi(argv[5]),hi=stoi(argv[6]);
 assert(r>=4&&r<=K&&0<=j&&j<k&&k<t&&t<lo&&lo<hi&&hi<=K-r+4);
 init(); U expected=0;
 for(int u=lo;u<hi;u++){enumerate(u+1,r-4,bit(j)|bit(k)|bit(t)|bit(u));expected+=choose(K-u-1,r-4);assert(all==expected);
 cout<<"radius="<<r<<" first="<<j<<" second="<<k<<" third="<<t<<" fourth=["<<lo<<","<<u+1<<") all="<<all<<" hit="<<hit<<" corner="<<corner<<" rootpass="<<rootpass<<" acnodes="<<acnodes<<" revise="<<revise<<" nodes="<<nodes<<" success="<<success<<endl;}
 return 0;
}
