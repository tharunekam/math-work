function B3Local(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const score=row=>{let a=0,b=1,idx=[];for(let i=0;i<row.length;i++){const d=(i+1)**3;if(row[i]*b>a*d){a=row[i];b=d;idx=[i]}else if(row[i]*b===a*d){idx.push(i)}}const g=gcd(a,b);return {a:a/g,b:b/g,critical:idx};};
 const masks=row=>{let one=0n,two=0n,three=0n;for(const x of row){const s=BigInt(x);one|=1n<<s;two|=one<<s;three|=two<<s;}let twice=0n,once=0n;for(const x of row)twice|=three>>BigInt(x);for(const x of row)once|=twice>>BigInt(x);return{one,two,three,twice,once};};
 const valid=row=>{let nums=new Set();for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){let s=row[i]+row[j]+row[k];if(nums.has(s))return false;nums.add(s)}return true;};
 const options=(row,i,limit)=>{const others=row.filter((_,k)=>k!==i),{once,twice,three}=masks(others);let L=i===0?0:row[i-1]+1,H=Math.min(limit,i===row.length-1?limit:row[i+1]-1);if(L>H)return[];
 const span=H-L+1;let bits=((1n<<BigInt(span))-1n)&~(once>>BigInt(L));let out=[];
 while(bits){const low=bits&-bits,hex=low.toString(16),x=L+(hex.length-1)*4+({1:0,2:1,4:2,8:3}[hex[0]]);bits-=low;const s=BigInt(x);if(!((twice>>(2n*s))&1n)&&!((three>>(3n*s))&1n))out.push(x);}return out;};
 const descent=row=>{let r=[...row],changed=true;while(changed){changed=false;for(let i=0;i<r.length;i++){const v=options(r,i,r[i]-1);if(v.length){r[i]=v[0];changed=true;}}}if(!valid(r))throw Error('collision in descent');return r;};
 return {score,masks,valid,options,descent};
}
function repairPrice(original, depth, previous, workCap=8000000){
 const V=B3Local(),n=original.length,k=depth;let best=[...previous],winner=null,visits=0,sets=0,finished=true;
 const slots=[...original];const threshold=()=>Array.from({length:n},(_,i)=>Math.floor((best[0]*(i+1)**3-1)/best[1]));
 const fixedBad=()=>slots.some((x,i)=>x!==null&&x*best[1]>=best[0]*(i+1)**3);
 function search(single,pair,triple){
   if(visits++>=workCap){finished=false;return;}
   if(fixedBad())return;
   if(slots.every(x=>x!==null)){
     if(!V.valid(slots))throw Error('invalid completed row');
     const v=V.score(slots);best=[v.a,v.b];winner=[...slots];return;
   }
   let two=0n,one=0n;const picked=slots.filter(x=>x!==null);for(const x of picked)two|=triple>>BigInt(x);for(const x of picked)one|=two>>BigInt(x);
   const cap=threshold(),lo=Array(n).fill(0),hi=[...cap];let bound=-1;
   for(let i=0;i<n;i++){bound++;if(slots[i]!==null)bound=slots[i];lo[i]=bound;}
   bound=cap[n-1]+1;for(let i=n-1;i>=0;i--){bound=Math.min(bound-1,cap[i]);if(slots[i]!==null)bound=slots[i];hi[i]=bound;}
   let idx=-1,opts=null;
   for(let i=1;i<n;i++)if(slots[i]===null){
     if(lo[i]>hi[i])return;const start=lo[i],len=hi[i]-start+1;
     let m=((1n<<BigInt(len))-1n)&~(one>>BigInt(start)),a=[];
     while(m&&(!opts||a.length<opts.length)){
       const bit=m&-m;m-=bit;const h=bit.toString(16),x=start+4*(h.length-1)+({1:0,2:1,4:2,8:3}[h[0]]);
       const s=BigInt(x);if(!((two>>(2n*s))&1n)&&!((triple>>(3n*s))&1n))a.push(x);
     }
     if(!a.length)return;
     if(!opts||a.length<opts.length){opts=a;idx=i;}
   }
   for(const x of opts){
     if(!finished)return;
     if(x*best[1]>=best[0]*(idx+1)**3)break;
     slots[idx]=x;const sh=BigInt(x),nextSingle=single|(1n<<sh),nextPair=pair|(nextSingle<<sh);
     search(nextSingle,nextPair,triple|(nextPair<<sh));slots[idx]=null;
   }
 }
 function subsets(i,left){
   if(!finished)return;
   if(!left){if(fixedBad())return;sets++;const m=V.masks(slots.filter(x=>x!==null));search(m.one,m.two,m.three);return;}
   for(let j=i;j<=n-left;j++){
     const blocked=slots.slice(i,j).some((x,k)=>x!==null&&x*best[1]>=best[0]*(i+k+1)**3);if(blocked)break;
     slots[j]=null;subsets(j+1,left-1);slots[j]=original[j];if(!finished)return;
   }
 }
 subsets(1,depth);return {depth,initial:previous,best,row:winner,visits,subsets:sets,complete:finished};
}
const row=[0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358];
const results=[];
for(let n=1;n<=7;n++){
  const r=repairPrice(row,n,[5284,4913],1000000);
  if(!r.complete||r.row)throw Error("local isolation did not replay");
  results.push({changed_slots:n,eligible_subsets:r.subsets,visited_nodes:r.visits});
}
console.log(JSON.stringify(results,null,2));
