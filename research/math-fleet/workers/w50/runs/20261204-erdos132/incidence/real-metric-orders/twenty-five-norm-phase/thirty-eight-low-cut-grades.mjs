import {readFileSync} from "node:fs";
import {aggregate,unit} from "./two-large-digit-joint-partitions.mjs";
const G9=[1,3,5,7,9,12,13,16,19,...Array(25).fill(99)];
function candidateRows(m,k,c){const out=[];function go(w,v,lo){if(v){if(w.length>=G9[c])return;for(let i=lo;i<=Math.min(v,G9[k]);i++)go([...w,i],v-i,i);return;}const s=w.length,M=w.at(-1);if(s>25)return;if(c<=8&&s>=16&&M>1)return;
if(k===1&&M>3||k===1&&M===3&&w.filter(z=>z>1).length>1)return;
if(k===1&&s>=8){const marks=w.filter(v=>v===2).length;if(marks>=5&&c<=8||marks>=4&&c<=7)return;}
if(c===1&&s>1&&m>=17){if(M>=3&&s!==2)return;if(M>=3&&w[0]!==1)return;if(M>2*k+1)return;if(M===17&&k===8)return;}
const E=w.reduce((z,d)=>z+d*(d-1)/2,0),reserve=w.reduce((z,v)=>z+Math.max(0,v-G9[k-1]),0);out.push({w,E,reserve});}go([],m,1);return out;}

function nestedParents(weights,n,K,kStart=1){
 const L=n+1,total=weights.reduce((q,w)=>q+w*(w-1)/2,0),diameter=total-(K-1)*L;
 const result={weights,n,K,diameter,scalar:0,fixed:{},keep:[]};
 for(let k=kStart;k<K;k++){if(k>=3&&k<=7)continue;const c=K-k,alternatives=weights.map(w=>candidateRows(w,k,c)),parts=[];
  function walk(i,E,reserve){
   if(i<alternatives.length){for(const item of alternatives[i]){parts.push(item.w);walk(i+1,E+item.E,reserve+item.reserve);parts.pop();}return;}
   if(parts.every(p=>p.length===1))return;
   if(c===8&&(k===1||k===2)&&parts.some(p=>p.length>=17&&p.every(v=>v===1)))return;
   reserve=Math.max(1,reserve);if(reserve>diameter||E<(k-1)*L+reserve||total-E<c*L||total-E>c*L+diameter-reserve)return;
   const sites=parts.flat().sort((a,b)=>a-b);
   if(k>=2&&sites.reduce((u,x)=>u+Math.min(unit[x]??x*(x-1)/2,Math.floor(3*x/2)),0)<L)return;
   result.scalar++;if(!aggregate(k,sites,L,Math.min(diameter,E-(k-1)*L),L+diameter-reserve))return;
   result.fixed[k]=(result.fixed[k]||0)+1;
   if(parts.some(P=>P.reduce((u,z)=>u+z,0)-P.at(-1)>=2&&P.at(-1)>2*c*c))return;
   if(parts.some(P=>P.filter(z=>z>=2).length>=2&&P.at(-1)>c*c))return;
   if(k===1&&parts.some(P=>c<=8&&P.length>=9&&P.filter(z=>z===2).length>=4))return;
   if(k===2){
    const fours=sites.filter(x=>x===4).length;
    if(sites.at(-1)>=4&&parts.some(P=>{const s=P.length,m=P.filter(z=>z>=3).length;return c<=7&&(m>=5&&s>=6||m>=4&&s>=8)||c<=8&&(m>=5&&s>=8||m>=4&&s>=9)||c<=9&&(m>=6&&s>=8||m>=4&&s>=16);} ))return;
    if(sites.at(-1)===4&&3*fours>Math.min(diameter,E-L)&&parts.some(P=>{const r=P.filter(z=>z===4).length;return c<12&&r>=4||c<=7&&(r>=2&&P.length>=5||r>=3&&P.length>=4);}))return;
   }
   result.keep.push({k,c,E,reserve,parts:parts.map(p=>p.slice())});
  }walk(0,0,0);
 }
 return result;
}
const input=[[2,2,6,7,26],[2,3,6,6,26],[2,4,5,6,26],[3,3,5,6,26],[3,4,5,5,26],[1,3,6,7,26],[4,4,4,4,27],[4,4,4,5,26],[1,4,5,7,26],[2,14,25],[2,15,24],[2,16,23],[2,17,22],[2,18,21],[2,19,20],[3,8,30],[3,13,25],[3,14,24],[3,15,23],[3,16,22],[3,17,21],[3,18,20],[3,19,19],[4,7,30],[4,8,29],[4,9,28],[4,12,25],[4,13,24],[4,14,23],[4,15,22],[4,18,19],[5,6,30],[5,7,29],[5,8,28],[5,9,27],[5,10,26],[5,11,25],[5,12,24],[5,13,23],[5,17,19],[5,18,18],[6,6,29],[6,7,28],[6,8,27],[6,9,26],[6,10,25],[6,11,24],[6,16,19],[6,17,18],[7,7,27],[7,8,26],[7,9,25],[7,10,24],[7,15,19],[8,8,25],[8,9,24],[1,16,24],[1,17,23],[1,18,22],[1,19,21],[1,20,20]];
const extra=[{w:[2,4,11,25],n:44},{w:[3,3,11,25],n:44},{w:[5,11,25],n:44}];
const middle=[{"w":[2,2,2,18,19],"n":44},{"w":[2,2,2,18,19],"n":45},{"w":[2,2,19,19],"n":44},{"w":[2,2,19,19],"n":45},{"w":[2,2,19,19],"n":46},{"w":[2,2,19,19],"n":47},{"w":[2,3,18,19],"n":44},{"w":[2,3,18,19],"n":45},{"w":[3,19,19],"n":44},{"w":[3,19,19],"n":45},{"w":[3,19,19],"n":46},{"w":[3,19,19],"n":47},{"w":[3,19,19],"n":48},{"w":[4,18,19],"n":44},{"w":[4,18,19],"n":45},{"w":[5,17,19],"n":44}];
const selectionFile=process.argv.indexOf("--weights");
const selected=selectionFile>=0?JSON.parse(readFileSync(process.argv[selectionFile+1],"utf8")):
 process.argv.includes("--intermediate")?middle:input.map(w=>({w,n:w.length+38})).concat(extra);
if(selected.some(({w,n})=>!Array.isArray(w)||!Number.isInteger(n)||w.some((x,i)=>!Number.isInteger(x)||x<1||i>0&&x<w[i-1])||w.reduce((a,x)=>a+x,0)>n))throw Error("invalid nested weights");
const rows=[],unresolved=[];
for(const {w,n} of selected){
 const L=n+1,E=w.reduce((s,x)=>s+x*(x-1)/2,0),min=Math.max(8,w.at(-1)>19?9:8),max=1+Math.floor((E-1)/L);
 for(let K=min;K<=max;K++){
  const o=nestedParents(w,n,K),cut={};
  for(const r of o.keep){
   const flat=r.parts.flat(),cnt=(p,x)=>p.filter(z=>z===x).length;
   let reason=null;
   if(r.k===2){
    const delta=5*cnt(flat,4)+3*cnt(flat,3)+cnt(flat,2)-L;
    if(r.parts.some(p=>{const nr=cnt(p,4),mt=nr+Math.max(0,cnt(p,3)-delta);return mt>=6&&r.c<12||nr>=1&&mt>=4&&r.c<9;}))reason='triangle norms';
   }else if(r.k===1){
    if(cnt(flat,3)&&(cnt(flat,3)!==1||cnt(flat,2)))reason='diameter triangle';
    if(!reason&&r.parts.some(p=>{const s=p.length,d=cnt(p,2);return r.c<=9&&(s>=22||s>=16&&d>=4||d>=8)||r.c<=10&&(d>=8||d===7&&s>=10||d===6&&s>=14);}))reason='marked support';
    if(!reason&&K===8&&r.parts.some(p=>p.length>=14))reason='seven-distance core';
    if(!reason&&K===10&&r.parts.some(p=>{const s=p.length,d=cnt(p,2),t=cnt(p,3);return s>=20||s===19&&(d+t>0)||s===18&&(d>=3||t>0);} ))reason='nine-distance core';
    if(!reason&&K===11){
     const p=r.parts.at(-1),s=p.length,d=cnt(p,2),outside=w.slice(0,-1).reduce((z,x)=>z+x*(x-1)/2,0);
     // Only four/five collinear marks and support 24/25 can reach here.
     if((s===24||s===25)&&(d===4||d===5)){
      const cap=2*((s===25?75:69)+6*d)+d*(d-1)/2;
      if(cap+outside<6*L)reason='two line-bank quotas';
     }
    }
   }
   if(reason)cut[reason]=(cut[reason]||0)+1;
   else unresolved.push({weights:w,n,K,...r});
  }
  rows.push({weights:w,n,K,scalar:o.scalar,prior:o.keep.length,cut});
 }
}
console.log(JSON.stringify({rows,unresolved},null,2));
