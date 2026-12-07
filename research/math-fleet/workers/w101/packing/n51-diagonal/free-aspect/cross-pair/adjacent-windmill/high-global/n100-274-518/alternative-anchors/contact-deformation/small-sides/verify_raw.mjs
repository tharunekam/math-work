import {contactEquations,recoverContactDiagram} from '../wide-contact.mjs';
const api={contactEquations,recoverContactDiagram};
export const validateSmallBoards=(rows,reps)=>{
 let cells=0;const cases=[],cache=new Map();
 for(const [s,mask,r,hex] of rows){
  const b=reps[r],src=b[3],p=b[4].map(t=>t.slice(1)),n=p.length;
  if(!cache.has(r)){if(cache.size>=32)cache.delete(cache.keys().next().value);cache.set(r,[api.contactEquations(p,src),api.contactEquations(p.map(([x,y,w,h])=>[y,x,h,w]),src)]);}
  const [x,y]=cache.get(r),sg=BigInt('0x'+hex),signs=p.map((_,i)=>(sg>>BigInt(i))&1n?1n:-1n),evalAt=v=>BigInt(s)*v[n]+signs.reduce((a,e,j)=>a+e*v[j],0n);
  if(evalAt(x.boundary)!==BigInt(s)*x.det)throw Error('exterior');
  const labels=x.short.map(v=>{let t=evalAt(v)-x.det,two=2n*x.det;if(t<=0n||t%two||t>100n*two)throw Error('raw label');return Number(t/two);});
  if(new Set(labels).size!==n||labels.reduce((v,k)=>v|(1n<<BigInt(k-1)),0n).toString(16)!==mask)throw Error('inventory');
  const q=api.recoverContactDiagram(p,src,s,labels,x,y);if(!q)throw Error('diagram');
  const marked=new Uint8Array(s*s);
  for(const [k,a,b,w,h] of q){if(a<0||b<0||a+w>s||b+h>s)throw Error('bounds');for(let j=b;j<b+h;j++)for(let i=a;i<a+w;i++)if(marked[j*s+i]++)throw Error('overlap');}
  if(marked.some(v=>v!==1))throw Error('uncovered');cells+=s*s;cases.push([s,mask,r,hex]);
 }
 return {cases,cells};
};
