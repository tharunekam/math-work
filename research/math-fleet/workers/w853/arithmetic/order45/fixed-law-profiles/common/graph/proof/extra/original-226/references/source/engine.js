'use strict';
function reconstruct(L,z,graph,wide,original,fast,four,limit){
 let {raw,b,bundle}=z;
 if(L===12)({raw,b,bundle}=wide.specialize(raw,bundle,original));
 if(fast)raw=fast.apply(raw,four);
 const g=graph.instantiate(b,raw,bundle,L),s=g.scalar(),bank=g.standard(JSON.parse(raw['old-lists.json'])),v=s.cuts.some(r=>!r[6])?g.search(s,bank,limit):{stats:[],words:[]},c=g.close(v.words);
 return {scalar:s,graph:v,terminal:c};
}
function compare(x,y,where){if(JSON.stringify(x)!==JSON.stringify(y))throw Error('mismatch '+where);}
function certify(L,r,endpoint,population){
 const {scalar:s,graph:v,terminal:c}=r,words=v.words;
 if(s.n!==45||s.L!==L)throw Error('scope');
 const failed=s.local.failures;let next=failed.length?Math.min(...failed.map(x=>x.rawMinimum)):null;
 for(const row of s.cuts){if(row[0]!==next||row[1]<=row[0]||row.length!==7)throw Error('variance partition');next=row[1];}
 if((failed.length&&next!==727401)||(!failed.length&&s.cuts.length))throw Error('variance bound');
 if(new Set(words.map(f=>f.join(','))).size!==words.length)throw Error('duplicate word');
 for(const f of words)if(f.length!==45||f[0]!==0||new Set(f).size!==45||f.some(j=>!Number.isSafeInteger(j)||j<0||j>=45)||f.reduce((v,j,i)=>v+(j-i)**2,0)!==L)throw Error('word energy');
 if(L===12){
  if(!endpoint||endpoint.order!==45||endpoint.energy!==12||words.length!==1||c.covered||c.first!==0||c.planes.length||c.unresolved!==1)throw Error('exact exception');
  const f=Array.from({length:45},(_,i)=>i);for(let i=0;i<endpoint.profile.length;i++)f[i]=endpoint.profile[i];compare(f,words[0],'permanent indices');
  if(endpoint.natural!=='818918829096516697815324218466956649233030524960331917517605226402885081847979202133974973164233344499580928'||BigInt(endpoint.permanent)-BigInt(endpoint.natural)!==BigInt(endpoint.difference)||BigInt(endpoint.difference)<=0n)throw Error('exact integer comparison');
 }else{
  if(!c.covered||c.leaves!==words.length||c.planes.reduce((t,x)=>t+x[2],0)!==words.length)throw Error('terminal count');
  for(const [i,j,covered,price]of c.planes)if(!Number.isSafeInteger(i)||i<0||i>=words.length||j<0||j>=4||covered<1||BigInt(price)*256n*45n**2n<=BigInt(L)*1000000000n)throw Error('terminal price');
 }
 return {n:45,L,population,covered:true,cuts:s.cuts.length,visits:v.stats.reduce((t,a)=>t+a.visits,0),terminal:words.length,supports:c.planes.length,minimum:c.minimum,exactEndpoints:L===12?1:0};
}
module.exports={reconstruct,certify,compare};