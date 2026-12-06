function checkEighthIdentities(){
 const trim=v=>{while(v.length&&!v.at(-1))v.pop();return v}, add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))),mul=(a,b)=>{let r=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=(r[i+j]??0n)+a[i]*b[j];return trim(Array.from(r,x=>x??0n))}, sc=(a,k)=>trim(a.map(v=>v*k)),sub=(a,b)=>add(a,sc(b,-1n)),sq=x=>mul(x,x);
 function rem(a,b){let q=a.slice();while(q.length>=b.length)q=sub(q,Array(q.length-b.length).fill(0n).concat(sc(b,q.at(-1))));return q}
 const one=[1n],t=[0n,1n],B=[2n,0n,1n],D=[1n,0n,1n],T=[0n,1n,0n,1n],J=sub(sq(T),one),Q=add(sub(sq(B),B),one),G=add(sub(sq(B),sc(B,3n)),one),C=add(one,mul(B,J));
 const identities=[
 [Q,sub(mul(B,D),mul(sq(B),B))],
 [G,sub(mul(B,sq(t)),D)],[G,sub(sq(D),B)],[G,sub(mul(sq(t),D),one)],
 [G,sub(J,sq(t))]];
 for(const [mod,z] of identities)if(rem(z,mod).length)throw Error('Quartic residue identity');
 function evalAt(a,x,p){return Number((a.reduceRight((v,c)=>v*BigInt(x)+c,0n)%BigInt(p)+BigInt(p))%BigInt(p))}
 function local(a,p,x,v){if(evalAt(a,x,p)!==0||!evalAt(a.slice(1).map((c,j)=>c*BigInt(j+1)),x,p))throw Error('No simple root');const w=evalAt(v,x,p);if(Array.from({length:p},(_,i)=>i*i%p).includes(w))throw Error('Square residue');return [p,x,w]}
 const rows=[local(Q,7,1,mul([2n],B)),local(Q,19,5,[2n]),local(G,11,5,[2n])];
 for(const e of [1n,-1n]){const a=add(T,[e]);if(rem(sub(sq(sub(D,sc(t,e))),Q),a).length)throw Error('Cubic square root');rows.push(local(a,11,e===1n?2:9,mul(sc(D,2n),Q)));}
 if(sub(C,[-1n,0n,1n,0n,5n,0n,4n,0n,1n]).length)throw Error('Pencil');
 return rows;
}
const rows=checkEighthIdentities();
if(JSON.stringify(rows)!==JSON.stringify([[7,1,6],[19,5,2],[11,5,2],[11,2,2],[11,9,2]]))throw Error('Local square-class controls');
console.log(rows);
