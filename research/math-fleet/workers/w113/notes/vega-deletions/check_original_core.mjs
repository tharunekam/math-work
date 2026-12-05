import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function verifyCore(A,C){
 const V=A.map((_,i)=>i),bit=(m,i)=>(m>>i)&1,sub=(s,t)=>(s&t)===s;
 for(const u of V)for(const v of V){
  if(bit(A[u],v)!==bit(A[v],u)||bit(A[u],u))throw Error('Non-simple graph');
  if(bit(A[u],v)&&!!(A[u]&A[v]))throw Error('Triangle');
  if(!bit(A[u],v)&&!(A[u]&A[v]))throw Error('Missing common neighbor');
  if(u!==v&&A[u]===A[v])throw Error('Equal neighborhoods');
 }
 for(const r of C.maximal){
  if(r.colors.length!==3||r.colors.reduce((m,k)=>m|k,0)!==r.support||
    r.colors.some((m,i)=>r.colors.some((n,j)=>i!==j&&!!(m&n))||V.some(v=>bit(m,v)&&!!(A[v]&m))))throw Error('Improper coloring');
 }
 for(const r of C.minimal){
  const o=[...r.cycle,...r.clones,r.apex];
  if(o.length!==11||new Set(o).size!==11||o.reduce((m,v)=>m|1<<v,0)!==r.support)throw Error('Grötzsch embedding');
  for(let i=0;i<11;i++)for(let j=0;j<11;j++){
   const arc=(a,b)=>[1,4].includes((a-b+5)%5);
   const expected=i===10?(j>=5&&j<10):j===10?(i>=5&&i<10):i>=5&&j>=5?false:arc(i%5,j%5);
   if(!!bit(A[o[i]],o[j])!==expected)throw Error('Wrong Mycielski adjacency');
  }
 }
 let pos=0,neg=[];
 for(let m=0;m<8192;m++){
  const a=C.maximal.some(r=>sub(m,r.support)),b=C.minimal.some(r=>sub(r.support,m));
  if(a===b)throw Error('Unresolved coloring '+m);
  if(a)pos++;else neg.push(m);
 }
 if(pos!==8183||JSON.stringify(neg)!==JSON.stringify(C.excluded))throw Error('Color census');
 const perms=[],p=Array(13).fill(-1),used=new Set(),pop=x=>x?1+pop(x&(x-1)):0;
 function search(k){
  if(k===13){perms.push([...p]);return;}
  for(const v of V)if(!used.has(v)&&pop(A[k])===pop(A[v])&&
    V.slice(0,k).every(i=>bit(A[i],k)===bit(A[p[i]],v))){used.add(v);p[k]=v;search(k+1);p[k]=-1;used.delete(v);}
 }
 search(0);
 const arr=xs=>xs.map(a=>a.join(',')).sort().join('|');
 if(perms.length!==8||arr(perms)!==arr(C.automorphisms))throw Error('Automorphism census');
 return {threeColorable:pos,fourChromatic:neg.length,minimalGroetzsch:C.minimal.length,maximalThreeColorable:C.maximal.length,endomorphisms:perms.length};
}
const source=readFileSync(process.argv[2],'utf8'),c=JSON.parse(readFileSync(process.argv[3],'utf8'));
if(createHash('sha256').update(source).digest('hex')!==c.graph_guard_sha256)throw Error('Original adjacency mismatch');
const row=source.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const a=[...row.matchAll(/\| \d+ => (\d+)/g)].map(m=>+m[1]);
console.log(JSON.stringify(verifyCore(a,c)));
