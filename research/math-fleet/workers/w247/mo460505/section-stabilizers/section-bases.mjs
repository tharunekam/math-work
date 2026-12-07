import assert from 'node:assert/strict';
function sectionBases(T){const V=Array.from({length:13},(_,i)=>i),lines=T.map(r=>r.reduce((s,v)=>s|1<<v,0)),pop=new Uint8Array(8192);for(let i=1;i<8192;i++)pop[i]=pop[i>>1]+(i&1);let best=14;const hist={},w=[];for(let s=0;s<8192;s++){const k=pop[s];let m=s;for(;;){let n=m,once=0,twice=0;for(const q of lines)if(pop[q&m]>=2){twice|=once&q;once|=q;}n|=twice;if(n===m)break;m=n;}if(m===8191){hist[k]=(hist[k]||0)+1;if(k<best){best=k;w.length=0;}if(k===best)w.push(V.filter(i=>s>>i&1));}}return {best,hist,first:w[0],witnesses:w.length};}
const cyclic=[];
for(let i=0;i<13;i++)for(const b of [[0,1,4],[0,2,7]])cyclic.push(b.map(x=>(i+x)%13).sort((a,b)=>a-b));
const reversed=new Set(['0,1,4','0,2,7','2,4,9','1,7,9']);
const noncyclic=cyclic.filter(s=>!reversed.has(s.join(','))).concat([[2,7,9],[1,4,9],[0,1,7],[0,2,4]]);
for(const rows of [cyclic,noncyclic]){
 assert.equal(rows.length,26);
 for(let i=0;i<13;i++)for(let j=0;j<i;j++)assert.equal(rows.filter(s=>s.includes(i)&&s.includes(j)).length,1);
}
const results=[cyclic,noncyclic].map(sectionBases);
assert.deepEqual(results.map(q=>[q.best,q.witnesses,q.hist[8]]),[[5,273,1287],[5,288,1287]]);
console.log(JSON.stringify(results));
