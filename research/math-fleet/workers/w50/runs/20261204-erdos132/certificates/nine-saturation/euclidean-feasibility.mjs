import fs from "node:fs";

function judgeNine(records,fields){
 function g(a,b){return b?g(b,a%b):(a<0n?-a:a)}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);let d=g(a,b)*(b<0n?-1n:1n);if(!b)throw Error("zero");return [a/d,b/d]}
 const aq=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mq=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),nq=a=>[-a[0],a[1]],dq=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),sq=(a,b)=>aq(a,nq(b));const q=s=>{let[a,b]=String(s).split("/");return Q(a,b||1n)},z=q(0),o=q(1),sg=a=>a[0]<0n?-1:a[0]>0n?1:0;
 const compare=(a,b)=>sg(sq(a,b)),plus=(x,y)=>[aq(x[0],y[0]),aq(x[1],y[1])],minus=(x,y)=>[sq(x[0],y[0]),sq(x[1],y[1])];const zero=[z,z];
 let out=[];
 for(const r of records){const [sol]=fields[r.id].solutions,f=sol.f?.map(q),v=sol.lengths.map(a=>Array.isArray(a)?a.map(q):[q(a),z]);let C=f?dq(nq(f[0]),f[2]):z,B=f?dq(nq(f[1]),f[2]):z;
  let mul=(x,y)=>{let cross=mq(x[1],y[1]);return [aq(mq(x[0],y[0]),mq(cross,C)),aq(aq(mq(x[0],y[1]),mq(x[1],y[0])),mq(cross,B))]};
  let delta=f?sq(mq(f[1],f[1]),mq(q(4),mq(f[0],f[2]))):o;
  if(f&&sg(delta)<=0){out.push({index:r.id,degree:2,embeddings:[],exclusion:"negative discriminant"});continue}
  const table=Array.from({length:9},()=>Array(9).fill(zero));let p=0;
  for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)table[i][j]=table[j][i]=v[+r.word[p++]];
  const G=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>minus(plus(table[0][i],table[0][j]),table[i][j]))),emb=[];
  for(let root of (f?[-1,1]:[0])){let sgn=value=>{let [a,b]=value;if(!f||!b[0])return sg(a);let base=sq(mq(mq(q(2),f[2]),a),mq(f[1],b)),d=mq(q(root),b),t;if(!base[0]||sg(base)===sg(d))t=sg(d);else t=sg(base)*compare(mq(base,base),mq(delta,mq(d,d)));return t*sg(f[2])};
   let bad=v.findIndex(x=>sgn(x)<=0);if(bad>=0){emb.push({root,negative_label:bad});continue}
   let anchor=null,neg=null,allZero=true;
   for(let i=1;i<9;i++)for(let j=i+1;j<9;j++){let det=minus(mul(G[i][i],G[j][j]),mul(G[i][j],G[i][j])),mark=sgn(det);if(mark!==0)allZero=false;if(mark<0&&!neg)neg=[i,j];if(mark>0&&!anchor)anchor=[i,j]}
   if(neg){emb.push({root,indefinite_minor:neg});continue}if(!anchor)throw Error("unexpected collinearity "+r.id);const[a,b]=anchor,det=minus(mul(G[a][a],G[b][b]),mul(G[a][b],G[a][b]));
   for(let i=0;i<9;i++)for(let j=i;j<9;j++){let rhs=minus(plus(mul(G[b][b],mul(G[i][a],G[j][a])),mul(G[a][a],mul(G[i][b],G[j][b]))),mul(G[a][b],plus(mul(G[i][a],G[j][b]),mul(G[i][b],G[j][a]))));let diff=minus(mul(det,G[i][j]),rhs);if(diff.some(x=>x[0]))throw Error("nonplanar "+r.id)}
   emb.push({root,positive_definite_anchor:[0,a,b],exact_verified_gram_entries:45});
  }
  out.push({index:r.id,degree:f?2:1,embeddings:emb});
 }
 return out;
}

const [rowsPath,fieldsPath]=process.argv.slice(2);
if(!rowsPath || !fieldsPath) throw Error("usage: node euclidean-feasibility.mjs records.json solutions9.json");
const records=JSON.parse(fs.readFileSync(rowsPath,"utf8"));
const fields=JSON.parse(fs.readFileSync(fieldsPath,"utf8")).by_pattern;
console.log(JSON.stringify(judgeNine(records,fields),null,2));
