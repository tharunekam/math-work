"use strict";

// A state records row/column masks of recent endpoints (ages 1,2), mature
// pending row/column totals U,L, their unmarked populations i,j, and the
// total number k of long edges started (promoted beyond age two).
function key(s){return s.join(",");}
function binom(n,k){let v=1;for(let j=1;j<=k;j++)v=v*(n+1-j)/j;return v;}
function choices(mask,a,b){
 const v=[{rest:mask,open:1,old:0,w:1},{rest:mask,open:0,old:1,w:1}];
 if(mask&1)v.push({rest:mask^1,open:0,old:0,w:a});
 if(mask&2)v.push({rest:mask^2,open:0,old:0,w:b});
 return v;
}
function transitions(s,a,b,R) {
 const [rm,cm,U,L,i,j,k]=s, out=new Map();
 for(const row of choices(cm,a,b))for(const col of choices(rm,a,b)) {
  if((row.old && j===L)||(col.old&&i===U))continue;
  const pr=Number(Boolean(col.rest&2)),pc=Number(Boolean(row.rest&2));
  if(k+pr+pc>R)continue;
  const nr=(col.rest<<1&3)|row.open,nc=(row.rest<<1&3)|col.open;
  const factor=row.w*col.w*(row.old?L-j:1)*(col.old?U-i:1);
  for(let ru=0;ru<=pr;ru++)for(let cu=0;cu<=pc;cu++) {
   const promote=2**(pr+pc-ru-cu); // previously marked, with two choices
   for(let ii=0;ii<=i+ru;ii++)for(let jj=0;jj<=j+cu;jj++) {
    const dest=[nr,nc,U+pr-col.old,L+pc-row.old,ii,jj,k+pr+pc];
    const w=factor*promote*binom(i+ru,ii)*binom(j+cu,jj);
    if(!Number.isSafeInteger(w))throw Error("use BigInt transition weights");
    const id=key(dest);
    if(out.has(id))out.get(id).weight+=BigInt(w);
    else out.set(id,{dest,weight:BigInt(w)});
   }
  }
 }
 return [...out.values()];
}
function automaton(R) {
 const states=[[0,0,0,0,0,0,0]],index=new Map([[key(states[0]),0]]),edges=[];
 for(let s=0;s<states.length;s++){
   const left=transitions(states[s],2,1,R),right=transitions(states[s],1,2,R);
   if(left.length!==right.length)throw Error("support mismatch");
   const out=[];
   for(let q=0;q<left.length;q++){
     const id=key(left[q].dest);
     if(id!==key(right[q].dest))throw Error("target mismatch");
     if(!index.has(id)){index.set(id,states.length);states.push(left[q].dest);}
     out.push([index.get(id),left[q].weight,right[q].weight]);
   }
   edges.push(out);
 }
 return {states,index,edges,ends:Array.from({length:R+1},(_,r)=>index.get(key([0,0,0,0,0,0,r])))};
}
function start(R) {
 const g=automaton(R);let a=g.states.map(()=>0n),b=a.slice();a[0]=1n;b[0]=1n;
 function step() {
  const x=a.map(()=>0n),y=b.map(()=>0n);
  for(let i=0;i<g.states.length;i++)if(a[i]||b[i])
    for(const [j,u,v] of g.edges[i]){x[j]+=a[i]*u;y[j]+=b[i]*v;}
  a=x;b=y;return g.ends.map(k=>[a[k],b[k]]);
 }
 return {step,states:g.states.length,edges:g.edges.reduce((n,e)=>n+e.length,0)};
}
function verify(R,limit) {
 const g=start(R),ties=Array.from({length:R+1},()=>[]),
   neg=Array.from({length:R+1},()=>[]),zero=Array.from({length:R+1},()=>[]);
 let tail;
 for(let n=1;n<=limit;n++){tail=g.step();tail.forEach(([a,b],r)=>{
    if(a<b)neg[r].push(n);if(a===b){if(a===0n)zero[r].push(n);else ties[r].push(n);}
 });}
 return {R,limit,states:g.states,edges:g.edges,negative:neg,positiveTies:ties,empty:zero,
 last:tail.map(([a,b])=>({bits: [a.toString(2).length,b.toString(2).length],
  mod1000000007:[String(a%1000000007n),String(b%1000000007n)]}))};
}
module.exports={start,verify};
if(require.main===module)console.log(JSON.stringify(verify(...process.argv.slice(2).map(Number))));
