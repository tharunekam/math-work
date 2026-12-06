#define main original_main
#include "radius11-ac.cpp"
#undef main
void ranged(int i,int k,U R,U lo,U hi){
 assert(lo<hi&&hi<=choose(K-i,k));
 if(lo==0&&hi==choose(K-i,k)){enumerate(i,k,R);return;}
 assert(k>0);U start=0;
 for(int j=i;j<=K-k;j++){
  U end=start+choose(K-j-1,k-1);
  if(lo<end&&start<hi)ranged(j+1,k-1,R|bit(j),max(lo,start)-start,min(hi,end)-start);
  start=end;if(start>=hi)break;
 }
}
int main(int argc,char**argv){
 assert(argc==7); int r=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]),t=stoi(argv[4]);U lo=stoull(argv[5]),hi=stoull(argv[6]);
 assert(r>=3&&r<=K&&0<=j&&j<k&&k<t&&t<K&&lo<hi&&hi<=choose(K-t-1,r-3));
 init();ranged(t+1,r-3,bit(j)|bit(k)|bit(t),lo,hi);assert(all==hi-lo);
 cout<<"radius="<<r<<" first="<<j<<" second="<<k<<" third="<<t<<" rank=["<<lo<<","<<hi<<") all="<<all<<" hit="<<hit<<" corner="<<corner<<" rootpass="<<rootpass<<" acnodes="<<acnodes<<" revise="<<revise<<" nodes="<<nodes<<" success="<<success<<endl;
 return 0;
}
