"use strict";
const {mixed}=require("./permutation-dual-capacity-61");
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function q(x,den=1n){if(Array.isArray(x))return x;let s=String(x),[a,b=""]=s.split(".");let n=BigInt(a+b),d=10n**BigInt(b.length)*BigInt(den),g=gcd(n,d);return[n/g,d/g];}
function add(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*d+b*c,b*d),[0n,1n]);}
function mul(...xs){return xs.map(x=>q(x)).reduce(([a,b],[c,d])=>q(a*c,b*d),[1n,1n]);}
function inv(x){const[a,b]=q(x);return q(b,a);}
function sub(a,b){return add(a,mul(-1,b));}
function div(a,b){return mul(a,inv(b));}
function pow(a,k){const[b,c]=q(a);return q(b**BigInt(k),c**BigInt(k));}
const checks=[];function less(name,u,v){const[x,y]=sub(v,u);if(x<=0n||y<=0n)throw Error(name);checks.push(name);}

function expLower(x,n){let term=q(1),sum=q(1);for(let k=1;k<=n;k++){term=div(mul(term,x),k);sum=add(sum,term);}return sum;}

function verify(profile,shape){
 const N=61,U=69,upper=q("1.19285"),thresholds=[[460,430,0],[430,400,0],[400,350,0],[350,280,0],[280,205,0],[205,160,0],[160,140,0],[140,126,0],[126,100,1408],[100,85,1418],[85,70,1413],[70,60,1412],[60,52,1406],[55,48,1406],[52,40,1393],[45,32,1383],[35,25,1374],[25,22,1374],[25,20,1368],[25,18,1360],[25,16,1355],[25,12,1339],[12,5,1313],[6,2,1290]],shelves=[];
 less("universal initial floor",upper,expLower(mul(".460",sub(pow(".625",2),q(1,256))),10));
 for(const [cap,lo,needed] of thresholds){const g=shape.verify(profile,N,cap),y=mixed(N,U,cap,lo,g),co=q(y.weightedUnits,10000000n);
  if(needed)less("uniform interpolation gain "+lo,q(needed,1000),co);else less("static interval "+lo,upper,expLower(mul(q(lo,1000),sub(co,q(1,256))),10));
  shelves.push({cap,lo,rawOverlap:g.minimumRawOverlap,weightedCoefficientFloor:y.weightedCoefficientFloor,worstOrder:y.worstGainOrder});}
 return {orders:[N,U],shelves,staticFrom:".126",naturalBound:"1.19285"};}
module.exports={verify};
