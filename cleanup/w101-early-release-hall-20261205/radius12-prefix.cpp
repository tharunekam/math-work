#define main original_main
#include "radius11-ac.cpp"
#undef main
int main(int argc,char**argv){
  assert(argc==6); int r=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]),lo=stoi(argv[4]),hi=stoi(argv[5]);
  assert(r>=3&&r<=K&&0<=j&&j<k&&k<lo&&lo<hi&&hi<=K-r+3);
  init(); U expected=0;
  for(int t=lo;t<hi;t++){
    enumerate(t+1,r-3,bit(j)|bit(k)|bit(t)); expected+=choose(K-t-1,r-3); assert(all==expected);
    cout<<"radius="<<r<<" first="<<j<<" second="<<k<<" third=["<<lo<<","<<t+1<<") all="<<all<<" hit="<<hit<<" corner="<<corner<<" rootpass="<<rootpass<<" acnodes="<<acnodes<<" revise="<<revise<<" nodes="<<nodes<<" success="<<success<<endl;
  }
  return 0;
}
