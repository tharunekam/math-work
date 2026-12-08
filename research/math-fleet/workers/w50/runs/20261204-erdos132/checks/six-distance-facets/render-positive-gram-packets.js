'use strict';
function replayTrace(t){
 const wrap=p=>new Map(p.map(([a,b])=>[a,BigInt(b)])),zero=new Map(),one=wrap([[1,1]]),primes=[2,3,5,7,11],u=(k)=>wrap([[k,1]]);
 function put(p,m,x){if(!x)return;x+=(p.get(m)||0n);if(x)p.set(m,x);else p.delete(m);}
 function add(p,q,c=1n){const a=new Map(p);for(const [m,x]of q)put(a,m,c*x);return a;}
 function mul(p,q){const a=new Map();for(const [m,x]of p)for(const [n,y]of q)put(a,m*n,x*y);return a;}
 const same=(p,q)=>!add(p,q,-1n).size,hues=[one,...primes.slice(0,t.sparseGoals?Math.max(...Array.from(t.word,Number)):t.eliminants.length).map(u)],W=Array.from({length:t.N},()=>Array(t.N).fill(-1)),factors=[];
 let e=0;for(let i=0;i<t.N;i++)for(let j=i+1;j<t.N;j++)W[i][j]=W[j][i]=+t.word[e++];
 for(let i=1;i<hues.length;i++){factors.push(hues[i]);for(let j=0;j<i;j++)factors.push(add(hues[i],hues[j],-1n));}
 function minor(code){const digits=Array.from({length:7},(_,i)=>Math.floor(code/(16**i))%16),[b,i,j,k,u,v,w]=digits,D=(a,c)=>a===c?zero:hues[W[a][c]],g=(a,c)=>add(add(D(b,a),D(b,c)),D(a,c),-1n);
   let p=zero;for(const [x,y,z]of [[u,v,w],[v,w,u],[w,u,v]])p=add(p,mul(g(i,x),add(mul(g(j,y),g(k,z)),mul(g(j,z),g(k,y)),-1n)));return p;}
 const pool=t.minors.map(minor);
 for(const r of t.rows){if(!BigInt(r.scale))throw Error('zero scale');let a=mul(wrap([[1,r.scale]]),wrap(r.result)),b=zero;for(const p of r.factors){const x=wrap(p);if(!factors.some(y=>same(x,y)))throw Error('unapproved factor');a=mul(a,x);}for(const [i,p]of r.terms){if(!pool[i])throw Error('absent antecedent');b=add(b,mul(wrap(p),pool[i]));}
   if(!same(a,b))throw Error('invalid integer identity');pool.unshift(wrap(r.result));}
 for(let c=0;c<t.eliminants.length;c++){const norm=new Map();for(const [j,z]of t.eliminants[c].entries())put(norm,primes[c]**j,BigInt(z));if(!same(norm,pool[t.targetPoolIndices[c]]))throw Error('invalid projected target');}
 if(t.sparseGoals){if(t.sparseGoals.length!==t.targetPoolIndices.length)throw Error('sparse target count');for(const [i,p] of t.sparseGoals.entries())if(!same(wrap(p),pool[t.targetPoolIndices[i]]))throw Error('invalid sparse target');}
 return true;
}
function renderTrace(t,id){
 const poly=p=>'['+p.map(([k,z])=>'('+k+','+z+')').join(',')+']',primes=[2,3,5,7,11];
 const lists=(a,fn)=>'['+a.map(fn).join(',')+']';
 const rows=lists(t.rows,r=>'⟨'+r.scale+','+poly(r.result)+','+lists(r.factors,poly)+','+lists(r.terms,([i,p])=>'('+i+','+poly(p)+')')+'⟩');
 const targetTerms=t.sparseGoals||t.eliminants.map((p,i)=>p.flatMap((v,a)=>BigInt(v)?[[primes[i]**a,v]]:[]));
 const goals=lists(targetTerms,(p,i)=>'('+t.targetPoolIndices[i]+','+poly(p)+')');
 const word=Array.from(t.word).reduce((v,x,j)=>v+(BigInt(x)<<BigInt(3*j)),0n);
 const name='w'+String(id).padStart(4,'0');
 return 'def '+name+' : Packet :=\n  ⟨'+t.N+','+(t.sparseGoals?Math.max(...Array.from(t.word,Number))+1:t.eliminants.length+1)+','+word+','+lists(t.minors,String)+',\n  '+rows+',\n  '+goals+'⟩\n\ntheorem '+name+'_valid : valid '+name+' = true := by decide\n';
}
module.exports={replayTrace,renderTrace};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const alg=require('./seven-rigid-gram-eliminants.js'),build=require('./make-seven-positive-gram-trace.js'),shard=Number(process.argv[2]),dir=process.argv[3],count=Number(process.argv[4]||16);
 if(!dir||!Number.isInteger(shard)||shard<0||shard>=count)throw Error('usage: node ... SHARD OUTPUT [SHARD_COUNT]');
 fs.mkdirSync(dir,{recursive:true});const all=[...read('seven-anchor-word-banks.json').seven.map(w=>({idx:w.source_index,word:w.word})),...read('seven-five-labelled-patterns.json').patterns.filter(w=>w.externalClass==='zerodim')].sort((a,b)=>a.idx-b.idx);
 if(all.length!==389)throw Error('missing exact systems');const out=[];
 for(const row of all.filter((r,i)=>i%count===shard)){const t=build(row.word,7,alg);replayTrace(t);
   const name='PositiveGramWord'+String(row.idx).padStart(4,'0'),source='import PositiveGramPacket\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Erdos132.PositiveGramPacket.Cases\nopen Erdos132.PositiveGramPacket\n\n'+renderTrace(t,row.idx)+'\nend Erdos132.PositiveGramPacket.Cases\n#print axioms Erdos132.PositiveGramPacket.Cases.w'+String(row.idx).padStart(4,'0')+'_valid\n';
   fs.writeFileSync(path.join(dir,name+'.lean'),source);fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(t)+'\n');out.push({idx:row.idx,degree:t.degree,rawMinorCount:t.minors.length,derivedRows:t.rows.length,univariateGoals:t.eliminants.length,sourceBytes:Buffer.byteLength(source)});}
 fs.writeFileSync(path.join(dir,'trace-manifest.json'),JSON.stringify(out)+'\n');console.log(JSON.stringify(out));
}
