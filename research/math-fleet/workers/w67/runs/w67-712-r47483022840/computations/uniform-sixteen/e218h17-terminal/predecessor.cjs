const fs=require('node:fs');
const path=require('node:path');
function projectN(n,E,h,a,b,rootCap){
 const target=(n-3)*E,limit=n*rootCap-target,records=[];let first=0,best=0;
 function check(p){first++;let caps=[],prior=-1,local=0;
  for(let i=0;i<n;i++){
   if(p[i]!==prior){prior=p[i];let m=2*p[i],dp=Array(m+1).fill(-1e6);dp[0]=0;
    for(let j=0;j<n;j++)if(i!==j){let nx=Array(m+1).fill(-1e6);
     for(let c=Math.max(0,p[i]+p[j]-h);c<=Math.min(p[i],p[j]);c++)for(let z=c;z<=m;z++)nx[z]=Math.max(nx[z],dp[z-c]+b[h-p[i]-p[j]+c]);dp=nx;}
    local=Math.min(a[h-p[i]],Math.floor(dp[m]/(n-4)));
   } caps.push(local);
  }
  const total=caps.reduce((a,b)=>a+b,0);best=Math.max(best,total);
  if(total>=target)records.push([p.slice(),caps]);
 }
 function gen(lo,left,deg,def,p){if(left*lo>deg||def>limit)return;
  if(!left){if(deg===0)check(p);return;}
  for(let r=lo;r<=Math.min(h,Math.floor(deg/left));r++){const d=rootCap-a[h-r];if(def+d*left>limit)break;
   p.push(r);gen(r,left-1,deg-r,def+d,p);p.pop();}}
 gen(0,n,3*h,0,[]);return {first,best,records};
}
const T=JSON.parse(fs.readFileSync(path.join(__dirname,"previous-bounds.json"))).ordinary_upper_by_order_and_exact_holes;
let U={10:T[10].slice(),11:T[11].slice(),12:T[12].map((q,h)=>Math.min(q,124+h))};
for(let n=13;n<=17;n++){
 U[n]=[];
 for(let h=0;h<T[n].length;h++){
  let dp=Array(3*h+1).fill(-1e8);dp[0]=0;
  for(let i=0;i<n;i++)dp=dp.map((_,j)=>Math.max(...Array.from({length:Math.min(h,j)+1},(_,r)=>dp[j-r]+U[n-1][h-r])));
  U[n].push(Math.min(T[n][h],Math.floor(dp[3*h]/(n-3))));
 }
}
function reachable(p,i,h,set,signatureOnly) {
 const t=p[i],q=p.slice(0,i).concat(p.slice(i+1)),c=[];
 function go(j,remain,prev){
  if(j===q.length){if(remain)return false;
   const arr=q.map((v,k)=>v-c[k]).sort((a,b)=>a-b);
   if(!set.has(arr.join(",")))return false;
   let deg=c.slice().sort((a,b)=>b-a);let rhs=0;
   for(let k=1;k<=deg.length;k++){rhs+=deg[k-1];if(rhs>k*(k-1)+deg.slice(k).reduce((a,d)=>a+Math.min(k,d),0))return false;}
   return true;
  }
  const upper=Math.min(t,q[j],remain,(j>0&&q[j]===q[j-1])?prev:t);
  for(let d=Math.max(0,t+q[j]-h);d<=upper;d++){c[j]=d;if(go(j+1,remain-d,d))return true;}
  return false;
 }
 return go(0,2*t,t);
}

const low=projectN(14,218,17,U[13].map((v,h)=>Math.min(v,h===17?172:171)),U[12],172).records;
const tight=[];
for(const [p,c]of low){
  const cap=c.map((e,i)=>{
    const after=17-p[i];
    return p[i]>0&&after>=9&&after<=12?Math.min(e,160+after):e;
  });
  if(cap.reduce((a,b)=>a+b,0)>=2398)tight.push([p,cap]);
}
console.log(JSON.stringify({base:U,profiles:low,tight}));
