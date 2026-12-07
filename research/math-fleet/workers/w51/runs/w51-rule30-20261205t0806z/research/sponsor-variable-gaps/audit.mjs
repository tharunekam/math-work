import assert from 'node:assert/strict';
import fs from 'node:fs';
function exactMacro(K,cuts) {
 const n=2**K,full=(1n<<BigInt(n))-1n,mask=n-1,all=Array.from({length:n},(_,i)=>i);
 const table=[0,1].map(a=>all.map(s=>[0,1].map(e=>(((s<<1)|a)^(s|((s>>1)|(e<<(K-1)))))&mask)));
 const arr=b=>all.filter(s=>b>>BigInt(s)&1n),pack=s=>s.reduce((a,v)=>a|1n<<BigInt(v),0n),step=(A,a)=>pack(arr(A).flatMap(s=>table[a][s]));
 function apply(s,a,l){for(let j=0;j<l;j++)s=step(s,a);return s}
 function close(A,a){for(;;){let B=A|step(A,a);if(A===B)return A;A=B}}
 function macro(S){return [1,2,4,9].map((r,i)=>{let p=apply(S,1,r);if(r===9)p=close(p,1);let q=apply(p,0,cuts[i]),W=close(q,0);let prof='',V=p;for(let k=0;k<cuts[i];k++){let vv=new Set(arr(V).map(s=>s&1));prof+=vv.size===1?[...vv][0]:'?';V=step(V,0)}return {r,blackClosure:p,whiteClosure:W,profile:prof,next:W}})}
 let S=full,entries=[];for(;;){let rows=macro(S),next=rows.reduce((v,r)=>v|r.next,0n);entries.push({S,next,rows});if(S===next)break;S=next}
 return {K,cuts,entries};
}
const cert=JSON.parse(fs.readFileSync(new URL('capture.json',import.meta.url),'utf8'));
assert.deepEqual(JSON.parse(JSON.stringify(exactMacro(10,[10,8,9,9]),(k,v)=>typeof v==='bigint'?'0x'+v.toString(16):v)),cert);
function physicalRuns(pkg) {
 const K=pkg.K,N=2**K,small=(s,a,e)=>{let out=0;for(let j=0;j<K;j++){const west=j===0?a:(s>>(j-1))&1,center=s>>j&1,east=j===K-1?e:s>>(j+1)&1;out|=(west^(center|east))<<j;}return out},T=[0,1].map(a=>Array.from({length:N},(_,s)=>[small(s,a,0),small(s,a,1)]));
 const unpack=mask=>Array.from({length:N},(_,i)=>i).filter(i=>BigInt(mask)>>BigInt(i)&1n),step=(s,a)=>[...new Set(s.flatMap(i=>T[a][i]))],sub=(s,d)=>s.every(i=>d.includes(i)),run=(s,a,n)=>{for(let j=0;j<n;j++)s=step(s,a);return s};
 let checks=0,patterns=[];
 for(let j=0;j<pkg.entries.length;j++){const rec=pkg.entries[j],S=unpack(rec.S),D=unpack(rec.next);for(let i=0;i<4;i++){const row=rec.rows[i],r=[1,2,4,9][i],q=pkg.cuts[i],B=unpack(row.blackClosure),W=unpack(row.whiteClosure);for(const ok of [sub(run(S,1,r),B),r<9||sub(step(B,1),B),sub(run(B,0,q),W),sub(step(W,0),W),sub(W,D)]){if(!ok)throw Error('capture');checks++}if(j===pkg.entries.length-1){let a=B,prof='';for(let k=0;k<q;k++){let v=new Set(a.map(s=>s&1));if(v.size!==1)throw Error('not unique');prof+=[...v][0];a=step(a,0)}if(!W.every(s=>s&1))throw Error('padding');patterns.push(prof)}}}
 return {width:K,physical_transitions:4*N,unbounded_capture_inclusions:checks,black_lengths:[1,2,4,'>=9'],white_thresholds:pkg.cuts,stages:pkg.entries.length-1,stable_population:unpack(pkg.entries.at(-1).S).length,masked_white_profiles:patterns,scope:'Arbitrary periodic mixtures, no prescribed first black length, universal right-half capture in four blocks. Requires stock Lean acceptance.'};
}
process.stdout.write(JSON.stringify(physicalRuns(cert),null,2)+'\n');
