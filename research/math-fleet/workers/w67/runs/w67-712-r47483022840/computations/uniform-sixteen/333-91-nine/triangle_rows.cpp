#include "local.hpp"
int main(int argc,char**argv){
 H=stoi(argv[1]);minB=2;prepareDegrees();
 for(int p=0;p<int(patterns.size());p++){
  vector<Atom>a;
  for(int h=0;h<=H-2;h++)for(int b=2;b<=6;b++)for(auto o:choices[p][h][b])for(int g=o.qLow;g<=o.qHigh;g++)a.push_back({h,b,o.u,g,5*b-17-h-o.u*(o.u+1)/2-g});
  map<array<int,7>,array<int,2>> result;
  for(int i=0;i<int(a.size());i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
    auto A=a[i],B=a[j],C=a[k];int bs=A.b+B.b+C.b,hs=A.h+B.h+C.h,gs=A.g+B.g+C.g,us=A.u+B.u+C.u,w=A.w+B.w+C.w;
    if(gs>7||hs>2*H)continue;
    int mh=max({A.h,B.h,C.h});Triple u{A.u,B.u,C.u};sort(u.begin(),u.end());
    for(int m=0;m<=min({H,hs/2,hs-mh});m++)if(weights(p,u,m,27-bs-us,w)){
        array<int,7> key{bs,hs,gs,u[0],u[1],u[2],mh};
        if(!result.count(key)||m<result[key][0])result[key]={m,w};break;
    }
  }
  for(auto const&[key,info]:result){cout<<p;for(int x:key)cout<<' '<<x;cout<<' '<<info[0]<<' '<<info[1]<<std::endl;}
 }
}
