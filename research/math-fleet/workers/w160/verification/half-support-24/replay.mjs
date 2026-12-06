import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
export const exactJSON=raw=>JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'));
export function hash(buf){return {bytes:buf.length,sha256:createHash('sha256').update(buf).digest('hex'),git_blob:createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex')}}
export function bisect(p,i,j){
 if(!Number.isInteger(i)||!Number.isInteger(j)||i<0||i>=j||j>=10)throw Error('invalid ordered split');
 const middle=p[i].map((x,k)=>(x+p[j][k])/2);
 if(!middle.every(Number.isSafeInteger))throw Error('nonintegral midpoint');
 const a=p.slice(),b=p.slice();a[j]=middle;b[i]=middle;return [a,b];
}
export function policyBound(p,bank,edges){
 if(!Array.isArray(bank)||!bank.length)throw Error('empty policy');
 const bound=15360n**2n/25n;
 const matrix=Array(55).fill(0n);let total=0n;
 for(const [mass,selector] of bank){
  if(!/^[0-9]+$/.test(String(mass))||BigInt(mass)<=0n||!Array.isArray(selector)||selector.length!==10)throw Error('policy dimensions');
  const weight=BigInt(mass);total+=weight;
  const halves=selector.map((word,i)=>{
   if(!Number.isInteger(word)||word<0||word>=10240)throw Error('word');
   const pivot=Math.floor(word/1024),mask=word%1024;
   if(mask>>pivot&1)throw Error('repeated pivot');
   const cap=p[i];if(cap.length!==10||cap.some(x=>!Number.isSafeInteger(x)||x<0)||cap.reduce((s,x)=>s+x,0)!==15360)throw Error('capacity');
   const h=cap.map((v,k)=>BigInt(mask>>k&1?v:0));
   h[pivot]=7680n-h.reduce((s,x)=>s+x,0n);
   if(h.some((x,k)=>x<0n||x>BigInt(cap[k]))||h.reduce((s,x)=>s+x,0n)!==7680n)throw Error('unattainable half');
   return h;
  });
  let idx=0;
  for(let i=0;i<10;i++)for(let j=0;j<=i;j++){
   let energy=0n;for(const [u,v] of edges)energy+=halves[i][u]*halves[j][v]+halves[i][v]*halves[j][u];
   matrix[idx++]+=weight*energy;
  }
 }
 if(matrix.some(v=>v>bound*total))throw Error('weighted cross cost exceeds 1/25');
 return 55;
}
export function replay(tree,points,edges,ancestral=null){
 const stats={leaves:0,pending:0,weighted_pairs:0,policies:0,max_depth:0};let open=0n,max=0;
 function visit(t,p,base,d){
  stats.max_depth=Math.max(stats.max_depth,d);
  if(base?.policies&&JSON.stringify(t.policies)!==JSON.stringify(base.policies))throw Error('historical certificate changed');
  if(base?.children&&(!t.children||JSON.stringify(base.edge)!==JSON.stringify(t.edge)))throw Error('historical split changed');
  if(t.policies){if(t.children||t.pending)throw Error('ambiguous leaf');stats.weighted_pairs+=policyBound(p,t.policies,edges);stats.policies+=t.policies.length;stats.leaves++;return}
  if(t.children){if(t.children.length!==2||t.pending)throw Error('bad partition');const q=bisect(p,...t.edge);
   visit(t.children[0],q[0],base?.children?.[0],d+1);visit(t.children[1],q[1],base?.children?.[1],d+1);return}
  if(!t.pending&&!(Array.isArray(t.edge)&&t.edge.length===2&&typeof t.gap==='number'))throw Error('unrecognized pending leaf');
  if(d>max){open<<=BigInt(d-max);max=d}open+=1n<<BigInt(max-d);stats.pending++;
 }
 visit(tree,points,ancestral,0);
 stats.open_volume=[String(open),String(1n<<BigInt(max))];stats.complete=stats.pending===0;return stats;
}
