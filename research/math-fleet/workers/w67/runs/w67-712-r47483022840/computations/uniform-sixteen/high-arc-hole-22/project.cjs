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
const h22=projectN(16,334,22,A,B,272),h23=projectN(16,334,23,A,B,272);
if(h22.first!==55||h22.best!==4332||h22.records.length||h23.first!==5711||h23.records.length!==519)throw Error('invalid projection');
console.log(JSON.stringify({unconditional_caps:U,fifteen_caps_in_E334_A88:A,fourteen_caps_in_E334_A88:B,
22:{initial:h22.first,max:h22.best,remaining:h22.records.length},23:{initial:h23.first,max:h23.best,remaining:h23.records.length}},null,2));
