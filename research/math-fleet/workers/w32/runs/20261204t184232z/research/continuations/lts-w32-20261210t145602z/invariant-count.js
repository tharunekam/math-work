const fs=require('node:fs');
function invariantCount(data,mb){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],sub=([a,b],[c,d])=>[a-c,b-d],N=([a,b])=>a*a+b*b,check=(v,s)=>{if(!v)throw Error(s)};
 const out=[];
 for(const c of data.filter(x=>x.common)){const t=2**c.b,H=Array.from({length:t},(_,h)=>c.T.reduce((z,v,j)=>mul(z,[1n,BigInt(v)*(h>>j&1?-1n:1n)]),[1n,0n])),A=[];
 for(let h=0;h<t;h++){A.push(mul(H[h],H[0]));for(let k=1;k<t;k++)A.push(mul(H[h],sub(H[k],H[0])))}
 const inv=new Set(),ns=A.map(N);for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){const [x,y]=mul(A[j],[A[i][0],-A[i][1]]);inv.add([ns[i]+ns[j],x,y].join(","))}
 const J=inv.size,cases=mb.filter(x=>x.b===c.b).map(x=>{const m=x.buffers.length,expected=c.stats.K+J*(3**m-1)/2,expectedFingerprints=x.fingerprintK.map((_,k)=>k===0?c.stats.K:J*2**(k.toString(2).split("1").length-2));check(expected===x.K&&expectedFingerprints.every((y,i)=>y===x.fingerprintK[i]),"exact generic formula");return {buffers:m,n:x.n,actual:x.K,expected,expectedFingerprints}})
 out.push({b:c.b,baseN:A.length,K0:c.stats.K,J,orderedPairs:A.length**2,cases})
 }
 return out;
}
console.log(JSON.stringify(invariantCount(JSON.parse(fs.readFileSync('coupled-chords.json','utf8')),JSON.parse(fs.readFileSync('multiplicative-buffer.json','utf8'))),null,2));
