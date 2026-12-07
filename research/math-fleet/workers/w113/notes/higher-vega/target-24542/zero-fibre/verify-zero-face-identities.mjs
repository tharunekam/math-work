import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {blocks,physicalAdj} from '../../capacity-price-cones/generate-price-forest.mjs';
import {LP} from '../../target-22526/search-price-portfolios.mjs';
function read(path,sha){const b=readFileSync(new URL(path,import.meta.url));assert.equal(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex'),sha);return JSON.parse(b);}
const small=read('../../capacity-price-cones/24542-price-forest.json','4c7e961c10767d0503e368b12b1439167ad72a92');
const large=read('../../target-24543/price-forest.json','05b18ec8e3a9c8b236ef8457c02c1f097af3433c');
const registration=read('../../target-24543/signed-code-index-205.json','dbdd3f5fd02d54a455b44e002cd1c7472171d4a1');
function conicWitness(S,t,LP) {
 const j=S.findIndex(r=>r.every((x,k)=>x===t[k]));if(j>=0)return [1,[[j,1]]];if(t.every(x=>!x))return [1,[]];
 const A=t.map((_,j)=>S.map(r=>r[j]));const sol=LP(A.concat(A.map(r=>r.map(x=>-x))),t.concat(t.map(x=>-x)),S.map(()=>-1));if(sol.s!==0)throw Error('row not implied');
 const K=sol.x.flatMap((v,i)=>v>1e-7?[i]:[]),n=K.length;
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 const Z=A.map((r,i)=>K.map(j=>BigInt(r[j])).concat(BigInt(t[i])));
 for(let j=0;j<n;j++){const i=Z.findIndex((r,k)=>k>=j&&r[j]!==0n);if(i<0)throw Error('dependent');[Z[i],Z[j]]=[Z[j],Z[i]];
  for(let h=0;h<Z.length;h++)if(h!==j&&Z[h][j]){const row=Z[h].map((x,k)=>x*Z[j][j]-Z[j][k]*Z[h][j]),g=row.reduce(gcd,0n);Z[h]=g>1n?row.map(x=>x/g):row;}}
 const frac=K.map((_,j)=>{let a=Z[j][n],b=Z[j][j];if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];});
 const D=frac.reduce((a,[,b])=>a/gcd(a,b)*b,1n),W=frac.map(([a,b],j)=>[K[j],a*(D/b)]);
 if(W.some(([,x])=>x<=0n)||!t.every((a,k)=>W.reduce((z,[j,x])=>z+x*BigInt(S[j][k]),0n)===D*BigInt(a)))throw Error('bad rationalized identity');
 return [String(D),W.map(([j,c])=>[j,String(c)])];
}
function faceIdentities(s,h,reg,blocks,adj,LP) {
 const A=blocks(s,adj),B=blocks(h,adj),maps=[[1,2,3,4,5,6,7,8,9,10,11,12],[4,3,2,1,6,5,11,10,9,8,7,12]];
 const rows=(b,c)=>{const I=c>>b.n,U=c%(2**b.n);return b.base.concat(b.owner(I),b.choices(I,1,10).map(([m,r])=>m&U?r:r.map(x=>-x)),b.fail(I,U));};
 let forward=0,back=0,indirect=0;const out=[],rigid=new Set();
 for(let i=0;i<s.orbits.length;i++)for(const[k,p]of maps.entries()){
  for(let a=0;a<12;a++)for(let q=0;q<12;q++)if((A.nb[a]>>q&1)!==(B.nb[p[a]]>>p[q]&1))throw Error('physical adjacency');
  const c=s.orbits[i],I=c>>12,U=c%4096,mp=m=>p.reduce((a,j,q)=>a+((m>>q&1)<<j),0);let M=mp(I);if(!(B.nb[0]&M))M|=1;
  const hits=h.orbits.flatMap((z,j)=>(z>>13)===M&&((z%8192)&~1)===mp(U)?[j]:[]);
  if(hits.length<1||hits.length>2)throw Error('missing physical domain');const S0=rows(A,c),pieces=[];
  for(const j of hits){const v=h.orbits[j];const cut=hits.length===1?null:p.map(k=>(v&1?1:-1)*B.choices(v>>13,1,10).find(q=>q[0]===1)[1][k]);
   const S=cut?S0.concat([cut]):S0,T=rows(B,v).map(r=>p.map(z=>r[z]));
   const a=new Set(S.map(r=>r.join())),b=new Set(T.map(r=>r.join()));if(S.some(r=>!b.has(r.join())))throw Error('reverse inclusion');
   const proof=T.flatMap((t,k)=>a.has(t.join())?[]:[[k,...conicWitness(S,t,LP)]]);
   forward+=T.length;back+=S.length;indirect+=proof.length;pieces.push({h:j,cut,push:proof,pull:[]});}
  if(hits.length===2&&pieces[0].cut.some((v,k)=>v!==-pieces[1].cut[k]))throw Error('opposite cuts');
  out.push({i,k,p:pieces});if(hits.every(j=>reg.cones[j].status==='complete'&&j!==48&&j!==223))rigid.add(i);
 }
 if(out.length!==188||out.reduce((a,q)=>a+q.p.length,0)!==193||rigid.size!==80||forward!==11937||back!==11248||indirect!==647)throw Error('wrong map census');
 return {out,rigid:[...rigid].sort((a,b)=>a-b),forward,back,indirect};
}
const q=faceIdentities(small,large,registration,blocks,physicalAdj(),LP);
const left=small.orbits.map((_,i)=>i).filter(i=>!q.rigid.includes(i));
assert.deepEqual(left,[7,8,10,12,45,46,47,85,86,87,88,90,91,92]);
console.log(JSON.stringify({lower_cones:94,embeddings:2,pieces:193,forward:q.forward,reverse:q.back,nonliteral:q.indirect,direct_rigidity:q.rigid.length,extra_or_open:left}));
