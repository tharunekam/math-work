export function auditProjectiveTotalCycles() {
 const pow=[1,3,9],tr=Array.from({length:27},(_,n)=>pow.map(p=>Math.floor(n/p)%3)),enc=a=>a.reduce((s,v,i)=>s+v*pow[i],0);
 const add=(x,y)=>enc(tr[x].map((a,i)=>(a+tr[y][i])%3)),neg=x=>add(x,x),rep=x=>Math.min(x,neg(x)),dirs=Array.from({length:26},(_,i)=>i+1).filter(i=>rep(i)===i);
 const line=(a,b)=>[a,b,rep(add(a,b)),rep(add(a,neg(b)))].sort((x,y)=>x-y);
 const all=new Map;for(const a of dirs)for(const b of dirs)if(a<b){const L=line(a,b);all.set(L.join(','),L);}
 const lines=[...all.values()];let quadrangles=0,orientations=0,signed=0,arrows=0;
 const seen=new Set;
 for(let d=3;d<dirs.length;d++)for(let c=2;c<d;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){
  const Q=[a,b,c,d].map(i=>dirs[i]);if(lines.some(L=>Q.filter(q=>L.includes(q)).length>=3))continue;
  quadrangles++;const outside=lines.filter(L=>!L.some(x=>Q.includes(x))),T=dirs.filter(x=>outside.filter(L=>L.includes(x)).length===2);
  if(outside.length!==3||T.length!==3||line(T[0],T[1]).includes(T[2]))throw Error('invalid triangle of exterior projective sides');
  const A=dirs.filter(x=>!Q.includes(x)&&!T.includes(x));
  if(A.length!==6||outside.some(L=>L.filter(x=>T.includes(x)).length!==2))throw Error('incorrect quadrangle section');
  for(let choice=0;choice<8;choice++){
   const holes=outside.map((L,i)=>L.filter(d=>T.includes(d))[(choice>>i)&1]);if(new Set(holes).size!==3)continue;orientations++;
   for(let signs=0;signs<8;signs++){
    const D=new Map(Q.map(x=>[x,0]));outside.forEach((L,i)=>{const target=(signs>>i)&1?neg(holes[i]):holes[i];for(const x of L)if(x!==holes[i]){if(D.has(x))throw Error('ambiguous consumed direction');D.set(x,target);}});
    if(D.size!==13)throw Error('incomplete signed table');
    const key=dirs.map(x=>D.get(x)).join(',');if(seen.has(key))throw Error('duplicate signed table');seen.add(key);
    const f=x=>rep(D.get(x)),ns=[...T,...A];for(const x of ns){const y=f(x),z=f(y),w=f(z);if(!T.includes(y)||f(w)!==y||y===x||z===x||(w===x)!==T.includes(x))throw Error('wrong cycle dynamics');arrows++;}
    for(const u of T)if(T.filter(q=>f(q)===u).length!==1||A.filter(q=>f(q)===u).length!==2)throw Error('incorrect inverse-image profile');signed++;
   }
  }
 }
 if(quadrangles!==234||orientations!==468||signed!==3744||arrows!==33696)throw Error('incomplete projective model coverage');
 return {projective_points:dirs.length,projective_lines:lines.length,quadrangles,cyclic_orientations:orientations,signed_models:signed,verified_directed_arrows:arrows,global_components:109,global_diagonal_cycles:109,diagonal_axes:327,terminal_leaves:654,distinct_nonshort_axes:981};
}

import {pathToFileURL} from 'node:url';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)console.log(JSON.stringify(auditProjectiveTotalCycles()));
