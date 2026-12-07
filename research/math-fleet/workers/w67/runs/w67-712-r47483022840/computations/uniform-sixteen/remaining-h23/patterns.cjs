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
const A=U[15].map((e,h)=>Math.min(e,h<=19?271:272)),B=U[14].map((e,h)=>Math.min(e,h<=16?217:220));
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
const g14=U[14].map((v,h)=>Math.min(v,h<=16?217:218));
const g13=U[13].map((v,h)=>Math.min(v,h<=14?171:174));
const p20=projectN(15,272,20,g14,g13,218).records,p21=projectN(15,272,21,g14,g13,218).records;
const by20=new Map(p20.map(([p,c])=>[p.join(','),new Map(p.map((d,i)=>[d,c[i]]))]));
const by21=new Map(p21.map(([p,c])=>[p.join(','),new Map(p.map((d,i)=>[d,c[i]]))]));
const records=JSON.parse(fs.readFileSync(path.join(__dirname,'profiles.json')));
function generate(p,i,center){
 const q=p.slice(0,i).concat(p.slice(i+1)),v=[],out=[];
 function rec(j,remain,last){
  if(j===q.length){
   if(remain)return;
   const arr=q.map((r,k)=>r-v[k]),data=(center===3?by20:by21).get(arr.slice().sort((a,b)=>a-b).join(','));if(!data)return;
   const cs=v.slice().sort((a,b)=>b-a);let lhs=0;
   for(let z=1;z<=cs.length;z++){
    lhs+=cs[z-1];if(lhs>z*(z-1)+cs.slice(z).reduce((s,a)=>s+Math.min(z,a),0))return;
   }
   const hist=[];
   for(let k=0;k<q.length;k++){
    const a=q[k],b=v[k],bound=data.get(a-b);
    if(k&&a===q[k-1]&&b===v[k-1])hist[hist.length-1][2]++;
    else hist.push([a,b,1,bound]);
   }
   out.push(hist);return;
  }
  const max=Math.min(center,q[j],remain,j&&q[j]===q[j-1]?last:center);
  for(let d=0;d<=max;d++){v[j]=d;rec(j+1,remain-d,d);}
 }
 rec(0,2*center,center);return out;
}
for(let i=0;i<records.length;i++){
 const [p,c]=records[i],classes=[];
 for(const r of [2,3])if(p.includes(r)&&c[p.indexOf(r)]===272)classes.push([r,generate(p,p.indexOf(r),r)]);
 console.log(JSON.stringify(classes));
}
