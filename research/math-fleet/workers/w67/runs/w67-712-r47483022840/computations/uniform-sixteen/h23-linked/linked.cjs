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
const a20=new Set(p20.map(([p])=>p.join(','))),a21=new Set(p21.map(([p])=>p.join(',')));
const initial=projectN(16,334,23,A,B,272).records;
const final=[];
for(const [p,c]of initial){
 const cap=c.slice();
 for(const r of new Set(p))if((r===2||r===3)&&c[p.indexOf(r)]===272&&!reachable(p,p.indexOf(r),23,r===3?a20:a21)){
  for(let i=0;i<16;i++)if(p[i]===r)cap[i]=Math.min(271,cap[i]);
 }
 if(cap.reduce((s,x)=>s+x,0)>=4342)final.push([p,cap]);
}
const recorded=JSON.parse(fs.readFileSync(path.join(__dirname,'profiles.json')));
if(JSON.stringify(recorded)!==JSON.stringify(final))throw Error('profile reconstruction mismatch');
console.log(JSON.stringify({fifteen_twenty:p20.length,fifteen_twentyone:p21.length,sixteen_direct:initial.length,sixteen_refined:final.length}));
const hi=final,low=projectN(14,218,17,U[13].map((v,h)=>Math.min(v,h===17?172:171)),U[12],172).records;
const listed=JSON.parse(fs.readFileSync(path.join(__dirname,'low.json')));
if(JSON.stringify(low)!==JSON.stringify(listed))throw Error('initial fourteen-point profiles differ');
const remaining=JSON.parse(fs.readFileSync(path.join(__dirname,'initial-cuts.json'))).remaining_indices;
const s1=[],s2=[],s3=[],s4=[];
const rootPairs=(d)=>d.flatMap((v,j)=>j===d.indexOf(v)?[j]:[]);
const sum=a=>a.reduce((x,y)=>x+y,0);
for(const id of remaining){
  const [d,cap]=hi[id],pairs=new Map();
  for(const i of rootPairs(d)){
    const rest=d.filter((_,j)=>j!==i);
    for(const jj of rootPairs(rest)){
      const x=d[i],y=rest[jj],j=jj<i?jj:jj+1;
      if(x>y)continue;
      const c=x+y-6;if(c<0||c>Math.min(x,y))continue;
      const dest=rest.filter((_,k)=>k!==jj);
      const qids=low.flatMap(([q],k)=>q.every((v,a)=>v<=dest[a])?[k]:[]);
      if(qids.length)pairs.set([x,y].join(','),qids);
    }
  }
  if(!pairs.size)continue;
  s1.push(id);
  const caps=d.map((r,i)=>{
    const k=2*r;let dp=Array(k+1).fill(-9999);dp[0]=0;
    for(let j=0;j<16;j++)if(j!==i){
      const next=Array(k+1).fill(-9999);
      for(let c=0;c<=Math.min(r,d[j]);c++){
        const h=23-r-d[j]+c;if(h<0)continue;
        let e=B[h];
        if(h===17&&!pairs.has([Math.min(r,d[j]),Math.max(r,d[j])].join(',')))e=Math.min(217,e);
        for(let a=c;a<=k;a++)next[a]=Math.max(next[a],dp[a-c]+e);
      }
      dp=next;
    }
    return Math.min(cap[i],Math.floor(dp[k]/12));
  });
  if(sum(caps)>=4342)s2.push({id,caps,pairs});
}
const zeroSet=new Set(low.map(([p])=>p.join(',')));
const exact15={};
for(const h of [20,21]){
 const old=h===20?p20:p21,feasible=new Map();
 for(const [p,original]of old){
   let cap=original;const i=p.indexOf(h-17);
   if(i>=0&&cap[i]===218){
     const others=p.filter((_,j)=>j!==i);
     const possible=low.some(([q])=>q.every((v,j)=>v<=others[j]&&others[j]-v<=h-17));
     if(!possible||!reachable(p,i,h,zeroSet))cap=cap.map((v,j)=>p[j]===h-17?Math.min(217,v):v);
   }
   if(sum(cap)>=3264)feasible.set(p.join(','),cap);
 }
 exact15[h]=feasible;
}
for(const x of s2){
 const [p]=hi[x.id];let cap=x.caps.slice();
 for(const i of rootPairs(p)){
   const h=23-p[i];
   if(exact15[h]&&cap[i]===272&&!reachable(p,i,23,exact15[h]))cap=cap.map((v,j)=>p[j]===p[i]?Math.min(v,271):v);
 }
 if(sum(cap)>=4342)s3.push({...x,caps:cap});
}

const fourteen=new Set(s3.flatMap(x=>Array.from(x.pairs.values()).flat()));
for(const j of fourteen){
  const [h,cap]=low[j];
  if(h.filter(x=>x===0).length!==4||!h.includes(7)||sum(cap)!==2398||
     cap.some((e,i)=>e!==(h[i]===0?172:171)))throw Error('terminal E218 profile');
}
if(s3.length!==9||fourteen.size!==7)throw Error('unexpected projection');
console.log(JSON.stringify({starting_h23:remaining.length,low_deletions:low.length,after_pair:s1.length,
  after_pair_caps:s2.length,cap20:exact15[20].size,cap21:exact15[21].size,
  last_nine:s3.map(x=>x.id),necessary_E218:Array.from(fourteen).sort((a,b)=>a-b).map(jwt=>low[jwt][0])}));
