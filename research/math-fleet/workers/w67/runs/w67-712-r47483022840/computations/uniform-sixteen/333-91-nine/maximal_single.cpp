#include "local.hpp"
int main(int argc,char**argv){
 H=stoi(argv[1]);minB=2;prepareDegrees();long long per=0;int print=0;
 for(int p=0;p<int(patterns.size());p++){
  vector<Atom> a;
  for(int hi=0;hi<=H-2;hi++)for(int b=2;b<=6;b++)for(auto o:choices[p][hi][b])
    for(int g=o.qLow;g<=o.qHigh;g++)a.push_back({hi,b,o.u,g,5*b-17-hi-o.u*(o.u+1)/2-g});
  Outside outside{H,p,{}};
  for(int i=0;i<int(a.size());i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
    auto A=a[i],B=a[j],C=a[k];int bs=A.b+B.b+C.b,hs=A.h+B.h+C.h,gs=A.g+B.g+C.g,us=A.u+B.u+C.u,w=A.w+B.w+C.w;
    if(gs>7||hs>2*H)continue;
    int maxHit=bs+H-20;
    if(max({A.h,B.h,C.h,(hs+1)/2})>maxHit)continue;
    for(int hit=max({A.h,B.h,C.h,(hs+1)/2});hit<=min(maxHit,H);hit++){
      int doubles=hs-hit;if(doubles<0||doubles>hs-max({A.h,B.h,C.h}))continue;
      for(int m=(doubles+2)/3;m<=doubles;m++){
        int n=27-bs-us;
        int extra=n-2*(13-m); if(extra<0)continue;
        int third=min(13-m,extra);
        int loose=extra-third;
        int maxCommon=(13-m)+2*third+3*(loose/3)+(loose%3)*(loose%3-1)/2;
        if(maxCommon+doubles<max(18-2*gs,17-gs))continue;
        if(!weights(p,{A.u,B.u,C.u},m,27-bs-us,w))continue;
        auto &dp=outside.possibilities({A.u,B.u,C.u});
        if(dp.empty()||!(dp[58-bs][7-gs]&(1ull<<(3*H-hs))))continue;
        per++;if(print++<4)cerr<<p<<" b "<<A.b<<B.b<<C.b<<" h "<<A.h<<" "<<B.h<<" "<<C.h<<" m "<<m<<" hit "<<hit<<" g "<<A.g+B.g+C.g<<std::endl;goto done;
      }
    }done:;
  }
 }
 cout<<"H "<<H<<" single maximum matching patterns "<<per<<std::endl;
}
