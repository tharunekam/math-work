// W160 two-region chord certificates, exact integer arithmetic.
// Original 524 reference pairs and thresholds: see CONVEX-REGIONS.md and SEPARATE-DEFICITS.md.
// Inputs: ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57; separate-deficits.json blob dda0761a74d5029a40fbfbc0f4470223a3513fcd.
// node verify-split-segments.mjs ResidualPairs.lean separate-deficits.json
import {readFileSync} from 'node:fs';
function census(src,cert){
 const rows=src.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3).map(s=>s.match(/\d+/g).map(BigInt));
 const K=1000000n,N=rows.length; if(N!==524||cert.denominator!==Number(K)||cert.rows.length!==N)throw Error("shape");
 const cap=rows.map(([n,...t])=>t.slice(0,16).map((x,k)=>x+t[k+16]));
 const M=[],active=Array.from({length:N},()=>[]),kinds=[];
 for(let i=0;i<N;i++){
  const [n,...t]=rows[i],r=cert.rows[i];
  if(n!==BigInt(r.n)||r.index!==i||t.length!==32||t.reduce((a,b)=>a+b,0n)!==n||t.slice(0,16).reduce((a,b)=>a+b,0n)*2n!==n||(!r.left.usable&&!r.right.usable))throw Error("row");
  const types=[...(r.left.usable?[0]:[]),...(r.right.usable?[1]:[]),2];
  const margins=types.map(()=>[]);
  for(let j=0;j<N;j++){
   const m=rows[j][0];let d=0n,e=0n;
   for(let k=0;k<16;k++){let x=t[k]*m-cap[j][k]*n,y=t[k+16]*m-cap[j][k]*n;d+=x>0n?x:0n;e+=y>0n?y:0n}
   for(let l=0;l<types.length;l++){let z=types[l],q=BigInt(z===0?r.left.deficitUnits:z===1?r.right.deficitUnits:r.left.deficitUnits+r.right.deficitUnits);margins[l].push(q*n*m-K*(z===0?d:z===1?e:d+e))}
  }
  for(let l=0;l<types.length;l++){let id=M.length;M.push(margins[l]);kinds.push([i,types[l]]);for(let j=0;j<N;j++)if(M[id][j]>=0n)active[j].push(id)}
 }
 function reach(j,k){let a=0n,b=1n,id=-1;for(const z of active[j]){let u=M[z][j]*rows[k][0],v=M[z][k]*rows[j][0];if(v>=0n)return [1n,1n,z];let d=u-v;if(u*b>a*d){a=u;b=d;id=z}}return [a,b,id]}
 function valid(id,j,k,a,b){if(id<0)return false;const [i,z]=kinds[id],[n,...t]=rows[i],m=rows[j][0],l=rows[k][0],r=cert.rows[i];let d=0n,e=0n;for(let h=0;h<16;h++){let w=(b-a)*cap[j][h]*l+a*cap[k][h]*m,x=t[h]*m*l*b-w*n,y=t[h+16]*m*l*b-w*n;d+=x>0n?x:0n;e+=y>0n?y:0n}let q=BigInt(z===0?r.left.deficitUnits:z===1?r.right.deficitUnits:r.left.deficitUnits+r.right.deficitUnits);return K*(z===0?d:z===1?e:d+e)<=q*n*m*l*b}
 let common=0,split=0,uncovered=0,witnesses=[];
 for(let j=0;j<N;j++)for(let k=j+1;k<N;k++){
   const [a,b,i]=reach(j,k);if(a===b){common++;continue}
   const [c,d,h]=reach(k,j);if(a*d+c*b>=b*d){if(!valid(i,j,k,a,b)||!valid(h,j,k,a,b))throw Error("split witness");split++;witnesses.push([j,k,...kinds[i],...kinds[h],String(a),String(b)])}else uncovered++;
 }
 if(common!==2347)throw Error("baseline mismatch");
 return {centers:N,certificates:M.length,totalSegments:N*(N-1)/2,common,split,covered:common+split,uncovered,witnesses};
}
const result=census(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')));
const {witnesses,...summary}=result;
console.log(JSON.stringify(summary,null,2));
if(process.argv[4]) { const {writeFileSync}=await import('node:fs');writeFileSync(process.argv[4],JSON.stringify(witnesses)+'\n'); }
