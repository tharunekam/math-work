import {readFileSync} from 'node:fs';
import {A} from './verify_signature_maps.mjs';
import {negativePartPSD} from '../../minimal-capacity-triangles/quadratic_minorant.mjs';

const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
const ck=(ok,message)=>{if(!ok)throw Error(message);};
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
const sum=v=>v.reduce((s,x)=>s+x,0n);
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r;}return a;},g=gcd;
const dot=(r,v)=>r.reduce((a,x,i)=>a+x*v[i],0n);
const physical=Array.from({length:16},(_,i)=>i),ind=[];
for(let m=1;m<65536;m++){let nb=0;for(const j of physical)if(m>>j&1)nb|=A[j];if(!(nb&m)&&(m|nb)===65535)ind.push(m);}
const rot=physical.map(j=>j===10?10:j<5?(j+1)%5:j<10?5+(j-4)%5:11+(j-10)%5);
ck(physical.every(i=>physical.every(j=>(A[i]>>j&1)===(A[rot[i]]>>rot[j]&1))),'wrong pentagon rotation');
function det(M){if(M.length===1)return M[0][0];return M[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);}
function copositive(Q){
 // A negative minimum in the probability simplex has Q_I x = -1 after scaling.
 for(let m=1;m<2**Q.length;m++){
  const I=Q.map((_,k)=>k).filter(k=>m>>k&1),T=I.map(i=>I.map(j=>Q[i][j])),d=det(T);
  if(d!==0n && I.every((_,j)=>det(T.map(row=>row.map((v,k)=>k===j?-1n:v)))*d>0n))return false;
 }
 return true;
}
function extremes(R){
 const V=new Set();
 for(let a=0;a<R.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
  const t=[R[a],R[b],R[c],R[d]];let v=R[0].map((_,k)=>(k%2?-1n:1n)*det(t.map(r=>r.filter((_,j)=>k!==j))));
  if(v.every(x=>x===0n))continue;if(sum(v)<0n)v=v.map(x=>-x);
  if(R.some(r=>dot(r,v)<0n))continue;const g=v.reduce(gcd,0n);V.add(v.map(x=>x/g).join(','));
 }return V;
}
const results={};
for(const data of read('distinguished-cells.json')){
 const f=data.focal;ck([0,5,11].includes(f)&&!results[f],'wrong distinguished site');
 const groups=[31,992,31<<11,1<<10].map(m=>m&~(1<<f)).concat(1<<f);
 const nonnegative=groups.map((_,i)=>groups.map((_,j)=>+(i===j)));
 const defining=new Set(nonnegative.concat(ind.map(m=>groups.map(t=>2*pop(t)-5*pop(t&m)))).map(r=>r.join(',')));
 ck(data.rows.length===defining.size&&new Set(data.rows.map(r=>r.join(','))).size===defining.size&&data.rows.every(r=>defining.has(r.join(','))),'wrong capacity halfspaces');
 const R=data.rows.map(r=>r.map(BigInt)),P=data.V.map(v=>v.map(BigInt)),E=extremes(R);
 ck(P.length===E.size&&new Set(P.map(v=>v.join(','))).size===E.size&&P.every(v=>E.has(v.join(','))),'wrong extreme rays');
 const W=P.map(v=>physical.map(j=>v[groups.findIndex(t=>t>>j&1)])),roots=[];
 function pull(F,t,prefix){
  if(t.simplex){
   ck(t.simplex.join(',')===F.join(',')&&F.length+prefix.length===5,'wrong simple face');
   const J=prefix.concat(F);ck(det(J.map(i=>P[i]))!==0n,'degenerate simplex');roots.push(J);return;
  }
  ck(F.includes(t.pull),'apex outside current face');
  const incident=R.map(r=>F.filter(i=>dot(r,P[i])===0n)),proper=incident.filter(a=>a.length&&a.length<F.length);
  const facets=[...new Set(proper.filter(a=>!a.includes(t.pull)&&!proper.some(b=>a.length<b.length&&a.every(i=>b.includes(i)))).map(s=>s.join(',')))].sort();
  const provided=t.children.map(x=>incident[x.row].join(',')).sort();ck(facets.length>0&&facets.join(';')===provided.join(';'),'incomplete opposite facets');
  for(const c of t.children)pull(incident[c.row],c.cell,prefix.concat(t.pull));
 }
 pull(P.map((_,i)=>i),data.tree,[]);
 const stats={vertices:P.length,rootSimplexes:roots.length,proved:0,leaves:0,bisections:0,terms:0,polarizations:0,psdLeaves:0,copositiveLeaves:0,pentagonCoreLeaves:0,maxDepth:0,open:[]};
function visit(V,t,depth){stats.maxDepth=Math.max(stats.maxDepth,depth);if(t.split){const [i,j]=t.split;ck(t.split.length===2&&[i,j].every(x=>Number.isInteger(x)&&x>=0&&x<V.length)&&i!==j,'bad bisection');
 const [p,q]=t.ratio||[1,2];ck(Number.isSafeInteger(p)&&Number.isSafeInteger(q)&&0<p&&p<q,'interior cut ratio');
 const a=V[i],b=V[j],S=sum(a),T=sum(b),v=a.map((x,k)=>BigInt(q-p)*x*T+BigInt(p)*b[k]*S),d=v.reduce(g,0n),m=v.map(x=>x/d),L=V.slice(),R=V.slice();L[i]=m;R[j]=m;stats.bisections++;visit(L,t.left,depth+1);visit(R,t.right,depth+1);return;}
 if(t.pentagonCore){
  const G=t.pentagonCore;ck(G.length===5&&G.every(m=>Number.isInteger(m)&&m>0&&m<65536),'five nonempty classes');
  for(const [i,m] of G.entries())for(const [j,h] of G.entries()){
   ck(i===j||!(m&h),'overlapping pentagon classes');
   for(const k of physical)if(m>>k&1)ck((A[k]&h)===((i-j+5)%5===1||(j-i+5)%5===1?h:0),'incorrect pentagon join');
  }
  for(const v of V)for(const m of G)ck(115n*sum(v.map((w,k)=>w*BigInt(m>>k&1)))>=19n*sum(v),'insufficient class capacity');
  stats.leaves++;stats.pentagonCoreLeaves++;return;
 }
 const S=V.map(sum),Q=V.map(()=>V.map(()=>0n));ck(t.terms?.length,'missing portfolio');for(const [w,...codes] of t.terms){ck((/^[1-9][0-9]*$/).test(String(w))&&codes.length===V.length,'bad policy');const Y=codes.map((z,i)=>{ck(Number.isSafeInteger(z)&&z>=0,'invalid selector');const h=Math.floor(z/17),k=z%17;ck(h<65536&&!(h>>k&1),'bad occupancy code');const y=V[i].map((x,j)=>2n*x*BigInt(h>>j&1));if(k<16)y[k]=S[i]-sum(y);ck(y.every((x,j)=>x>=0n&&x<=2n*V[i][j])&&sum(y)===S[i],'false physical half');return y;});
 const D=Y.map(y=>A.map(m=>sum(y.map((v,k)=>v*BigInt(m>>k&1)))));for(let i=0;i<V.length;i++)for(let j=0;j<V.length;j++)Q[i][j]+=BigInt(w)*(4n*S[i]*S[j]-25n*sum(Y[i].map((x,k)=>x*D[j][k])));}
 ck(Q.every((r,i)=>r.every((x,j)=>x===Q[j][i])),'asymmetric cost');if(t.copositive){ck(copositive(Q),'negative quadratic value on the simplex');stats.copositiveLeaves++;}else if(t.psd){ck(negativePartPSD(Q),'negative PSD minorant');stats.psdLeaves++;}else ck(Q.every(r=>r.every(x=>x>=0n)),'negative polarized bound');
 stats.terms+=t.terms.length;stats.leaves++;stats.polarizations+=V.length*(V.length+1)/2;}

 ck(data.cells.length===roots.length,'wrong number of original simplexes');
 for(const [i,I] of roots.entries()){const c=data.cells[i];if(c===null){stats.open.push(i);continue;}
  ck(I.join(',')===c.I.join(','),'wrong original simplex');visit(I.map(j=>W[j]),c.tree,0);stats.proved++;}
 results[f]=stats;
}
ck(Object.keys(results).length===3,'missing physical orbit');
if(process.argv.includes('--require-complete'))ck(Object.values(results).every(s=>!s.open.length),'open original simplex');
console.log(JSON.stringify(results));
