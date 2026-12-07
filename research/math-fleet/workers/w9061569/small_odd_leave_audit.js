// Exact finite regression for SmallOddLeaveComponents.md; node small_odd_leave_audit.js
function audit(){
const pc=x=>{let r=0;for(;x;x&=x-1)r++;return r};
const require=(x,msg)=>{if(!x)throw Error(msg)};
const bits=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(x>>i)&1);
const make=(n,es)=>{const A=Array(n).fill(0);for(const [i,j] of es){A[i]|=1<<j;A[j]|=1<<i;}return A};
const out={labelledC4Free:0,oddSmallComponents:{"K2":0,"P4":0,"C4":0},c4ComponentPairs:0,k2c4Pairs:0,capacityChecks:0,blockPatterns:{},positiveControls:[]};
function verify(A,tag){
 const n=A.length, g=A.map(pc), L=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const k=pc(A[i]&A[j]);if(k>1)return false;
  if(!k){L[i]|=1<<j;L[j]|=1<<i;}
 }
 const ld=L.map(pc),comps=[];let seen=0;
 for(let i=0;i<n;i++)if(!(seen>>i&1)){
  let todo=[i],c=[];seen|=1<<i;
  while(todo.length){const v=todo.pop();c.push(v);for(const j of bits(L[v],n))if(!(seen>>j&1)){seen|=1<<j;todo.push(j)}}
  if(c.every(v=>g[v]%2&&ld[v]<=2))comps.push(c);
 }
 const pairs=[],cycles=[];
 for(const c of comps){
  const ends=c.filter(v=>ld[v]==1);
  let ord=[ends[0]??c[0]];
  for(let k=1;k<c.length;k++){const v=bits(L[ord[k-1]],n).find(j=>!ord.includes(j));require(v!==undefined,"path traversal");ord.push(v)}
  const m=c.length;let label;
  if(m===2&&ends.length===2){label="K2";pairs.push(ord);require(A[ord[0]]>>ord[1]&1,"K2 original")}
  else if(m===4&&ends.length===2){label="P4";const [a,b,c,d]=ord;require(g[b]===g[c]&&g[a]===g[d]&&g[a]===g[b]+2,"P4 degrees");require((A[a]>>b&1)&&(A[c]>>d&1)&&(A[a]>>d&1)&&!(A[a]>>c&1)&&!(A[b]>>c&1)&&!(A[b]>>d&1),"P4 edges")}
  else if(m===4&&!ends.length){label="C4";cycles.push(ord);require(c.every(v=>g[v]===g[c[0]]),"C4 degrees");for(const v of c)require(pc(A[v]&c.reduce((s,j)=>s|(1<<j),0))===1,"C4 original matching")}
  else throw Error("unexpected small component "+JSON.stringify({A,c,ends}));
  out.oddSmallComponents[label]++;
 }
 const mask=c=>c.reduce((s,j)=>s|(1<<j),0);
 for(let i=0;i<cycles.length;i++)for(let j=i+1;j<cycles.length;j++){
  const C=cycles[i],D=cycles[j],mC=mask(C),mD=mask(D);require(g[C[0]]===g[D[0]],"different C4 degree");
  let r=C.map(v=>pc(A[v]&mD)),s=D.map(v=>pc(A[v]&mC));
  require(r.every(x=>x===r[0]&&x<=1)&&s.every(x=>x===r[0]),"C4 cross block");
  if(r[0])for(const v of C)for(const w of D)require(pc(A[v]&A[w]&(mC|mD))<=1,"transported matchings overlap");
  out.c4ComponentPairs++;
 }
 for(const C of cycles)for(const P of pairs){require([...C,...P].every(v=>g[v]===g[C[0]]),"C4-K2 degree");require(P.every(v=>!(A[v]&mask(C))),"C4-K2 edge");out.k2c4Pairs++}
 const excluded=mask([...cycles,...pairs].flat());let cap=0;for(let v=0;v<n;v++)if(!(excluded>>v&1))cap+=Math.floor(g[v]/2);
 require(2*cycles.length<=cap,"exterior capacity");
 for(const C of cycles)for(const [i,j] of [[0,2],[1,3]])require(pc(A[C[i]]&A[C[j]])===1&&!(A[C[i]]&A[C[j]]&excluded),"opposite witness");
 out.capacityChecks++;
 if(tag)out.positiveControls.push({tag,degree:g,leave:L,components:comps});
 return true;
}
for(let n=0;n<=6;n++){const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);for(let x=0;x<2**es.length;x++){const A=make(n,es.filter((_,j)=>(x>>j)&1));if(verify(A))out.labelledC4Free++}}
require(verify(make(5,[[0,1],[0,2],[0,4],[1,2],[2,3]]),"exceptional P4"),"P4 control");
require(verify(make(10,[[0,1],[2,3],[0,4],[2,4],[1,5],[3,5],[0,6],[1,7],[2,8],[3,9],[4,6],[4,8],[5,7],[5,9],[6,9],[8,7]]),"two C4 components"),"C4 control");
const L=[10,5,10,5];
for(let b=0;b<65536;b++){
 const R=Array.from({length:4},(_,i)=>(b>>(4*i))&15),C=Array.from({length:4},(_,j)=>R.reduce((s,r,i)=>s|(((r>>j)&1)<<i),0));
 let ok=true;
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
  if((L[i]>>j&1)&&((R[i]&R[j])||(C[i]&C[j])))ok=false;
  if(i!==j&&pc(R[i]&R[j])>1)ok=false;
  if(pc(R[i]&L[j])!==pc(C[j]&L[i]))ok=false;
  if(((R[i^1]>>j)&1)+((R[i]>>(j^1))&1)>1)ok=false;
 }
 if(ok){const e=R.reduce((s,x)=>s+pc(x),0);require(e===0||(e===4&&R.every(r=>pc(r)===1)&&C.every(r=>pc(r)===1)),"cross block classification");out.blockPatterns[e]=(out.blockPatterns[e]??0)+1}
}
require(out.blockPatterns[0]===1&&out.blockPatterns[4]===4,"block count");
return out;
}
console.log(JSON.stringify(audit(),null,2));
