// Exact relaxation of global alternating stripe sums for oblong inventories.
// Half the even side is the weight. Transform (X/2,Y/2) to (u+v,u-v).
static vector<int> stripeLabels;
static vector<bitset<1405>> stripeReach;
static vector<int> stripeTotal;
static vector<unsigned char> stripeDone;
static U stripeRejects=0;
const bitset<1405>& stripeTable(U rem){
 if(stripeLabels!=labels || stripeReach.empty()){
  stripeLabels=labels;stripeReach.assign(bit(labels.size()),{});stripeTotal.assign(bit(labels.size()),0);stripeDone.assign(bit(labels.size()),0);stripeReach[0][0]=1;stripeDone[0]=1;
 }
 if(!stripeDone[rem]){U p=rem&(rem-1);int w=(labels[low(rem)]+1)/2;auto const& d=stripeTable(p);stripeReach[rem]=d|(d<<w);stripeTotal[rem]=stripeTotal[p]+w;stripeDone[rem]=1;}
 return stripeReach[rem];
}
bool stripeReachable(int x,int y,U rem){
 if(x%2||y%2)return false;
 auto const& d=stripeTable(rem);int t=stripeTotal[rem];
 for(int z:{(x+y)/2,(x-y)/2}){int a=t-z;if(a<0||a>2*t||a%2||!d[a/2])return false;}
 return true;
}
array<int,3> stripeSums(B const& b){
 int x=0,y=0,c=0;constexpr U even=0x5555555555555555ULL;
 for(int j=0;j<S;j++){
  int p=0,q=0;for(U z:b[j]){p+=pop(z&even);q+=pop(z&~even);}
  x+=p-q;y+=(j%2?-1:1)*(p+q);c+=(j%2?-1:1)*(p-q);
 }
 return {x,y,c};
}
bool stripeLine(B const& b,U rem){auto [x,y,c]=stripeSums(b);if(c||!stripeReachable(x,y,rem)){++stripeRejects;return false;}return true;}
