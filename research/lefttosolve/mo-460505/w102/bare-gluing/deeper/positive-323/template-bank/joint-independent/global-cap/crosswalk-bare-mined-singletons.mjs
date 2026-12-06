export function nativeBare51(g,rows,prior,proof,hash){
 const N=g.N,pos0=new Uint8Array(Math.ceil(N*N/8)),pos1=new Uint8Array(pos0.length),direct=new Set,out=[],shorts=[],implied=[],counts=[];
 const cell=(d,t)=>N*d+t,has=(B,k)=>!!(B[k>>3]&(1<<(k&7))),mark=(B,k)=>{B[k>>3]|=1<<(k&7);};
 for(const q of proof.witnesses){const d=q.direction,t=q.total,A=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d],S=new Set(q.seed),sum=q.seed.reduce(g.add,0),val=x=>A.includes(g.rep[x])?t:g.D[x];
  if(d!==g.rep[d]||new Set(A).size!==A.length||S.size!==3||![g.sub(q.seed[0],q.seed[1]),g.sub(q.seed[1],q.seed[2]),g.sub(q.seed[2],q.seed[0])].some(k=>val(k)>=0&&val(k)!==sum))throw Error('Unproved seed '+d+' '+t);
  for(const[a,b,k,u,c]of q.steps){if(a===b||!S.has(a)||!S.has(b)||S.has(c)||k!==g.rep[g.sub(a,b)]||u!==val(k)||g.add(g.add(a,b),c)!==u)throw Error('Invalid original-coordinate join');S.add(c);}
  if(S.size!==28)throw Error('Capacity witness too small');for(const k of A){const n=cell(k,t);if(direct.has(n))throw Error('Repeated new signed cell');direct.add(n);}counts.push([d,t,q.steps.length]);}
 const mandatory=new Map;for(let s=0;s<g.initial.length;s++)for(const d of [...g.initial[s].axes,g.initial[s].hole]){if(mandatory.has(d))throw Error('Repeated native direction');mandatory.set(d,s);}if(mandatory.size!==144)throw Error('Expected 144 compulsory directions');
 for(const [s,rr]of rows.entries()){const bits=new Uint8Array(Uint8Array.fromBase64(prior.signed_domains[s][2]).length),lost=[];for(const h of rr){for(const[d,t]of h.cells)mark(pos0,cell(d,t));const conflicts=h.cells.filter(([d,t])=>direct.has(cell(d,t)));if(conflicts.length){lost.push({native_id:h.id,conflicts});continue;}for(const[d,t]of h.cells)mark(pos1,cell(d,t));mark(bits,h.id-1);}
  out.push({support:s,previous:rr.length,remaining:rr.length-lost.length,domains_base64:bits.toBase64(),removed:lost});}
 if(hash(pos0)!==prior.current_native_positive_sha256)throw Error('Original positive signature changed');
 for(let d=1;d<N;d++)if(d===g.rep[d])for(let t=0;t<N;t++){const n=cell(d,t);if(!has(pos0,n)||has(pos1,n))continue;if(t===0){shorts.push(d);continue;}const A=[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]].sort((a,b)=>a-b);if(A[0]!==d)continue;if(A.some(x=>has(pos1,cell(x,t))||!has(pos0,cell(x,t))))throw Error('Non-uniform signed orbit loss');
  if(A.every(x=>direct.has(cell(x,t))))continue;const compulsory=[...A,g.rep[t]].filter(x=>mandatory.has(x));if(!compulsory.length)throw Error('No required original vector host');implied.push({arms:A,total:t,compulsory:compulsory.map(k=>[k,mandatory.get(k)])});}
 return{original_count:rows.flat().length,current_count:out.reduce((n,s)=>n+s.remaining,0),direct_cells:direct.size,physical_joins:counts.reduce((s,x)=>s+x[2],0),verified_obstructions:counts,native_positive_before:hash(pos0),native_positive_after:hash(pos1),extra_forbidden_longs:implied,short_cells_losing_native_support:shorts,per_support:out};
}
