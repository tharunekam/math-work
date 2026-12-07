'use strict';
function verify(read,full=true){
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;},get=k=>JSON.parse(read(k)),eq=(k,a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('exact mismatch in '+k);};
 const graph='state/graph/',as=k=>read(graph+'engine/'+k),r='state/source/',make=mod(read(r+'graph49-exposed.js')),step=mod(read(r+'batch.js')).step,meta=get(graph+'graph.json'),L=meta.L,saved=get(graph+'scalar/scalar.json');
 if(meta.n!==49||!Number.isSafeInteger(L)||L<=0||L%2)throw Error('invalid scope');
 if(full){const base=graph+'engine/kernel/inputs/';mod(read(base+'verify-inputs.js')).verify(k=>read(base+k));}
 const scalar=make.factory(as,L).scalar();eq('priced scalar',scalar,saved);
 const M=make.factory(as,L),refs=M.standard(),seeds=M.seedList(),bank=graph+'bank/';
 eq('standard supports',refs,get(bank+'baseline/initial.json'));eq('reference permutations',seeds,get(bank+'baseline/centres.json'));
 for(let j=0;j<seeds.length;j+=8){const a=M.seeds(j,j+8);eq('slope matrix chunk '+j,a,get(bank+'part-'+j+'/planes-'+j+'.json'));refs.push(...a);}
 const result=M.search(scalar,refs,300000);eq('graph states',result.stats,meta.stats);
 if(result.words.length!==meta.count||meta.wordTrees.length!==Math.ceil(meta.count/2000))throw Error('incorrect survivor count');
 for(let j=0;j<meta.count;j+=2000){const sparse=result.words.slice(j,j+2000).map(f=>f.flatMap((v,i)=>v===i?[]:[i,v]));eq('ordered words '+j,sparse,get(graph+'word-'+j+'/words-'+j+'.json'));}
 const states=[];let dir='state/',lastId=null;
 for(;;){const s=get(dir+'state.json');if(lastId!==null&&lastId!==s.graph)throw Error('state chain changes graph');lastId=s.graph;states.push(s);if(s.stage===0)break;if(!Number.isSafeInteger(s.stage)||s.stage<0||states.length>meta.count+1)throw Error('invalid stage sequence');dir+='previous/';}
 let live=result.words.map((_,j)=>j),floor=null,total=0;for(const [j,s] of states.reverse().entries()){if(s.stage!==j||s.n!==49||s.L!==L||!s.rows.length)throw Error('invalid batch stage');const a=step(M,49,L,result.words,live,s.rows.length);eq('layer supports '+j,a.rows,s.rows);eq('layer residual '+j,a.pending,s.pending);if(a.firstUnresolved!==null||s.firstUnresolved!==null||a.complete!==s.complete)throw Error('inconclusive layer');for(const rec of a.rows){if(BigInt(rec[3])*256n*49n*49n<=BigInt(L)*1000000000n)throw Error('non-strict support');floor=floor===null||BigInt(rec[3])<BigInt(floor)?rec[3]:floor;}total+=s.rows.length;live=a.pending;}
 if(live.length)throw Error('positive number of unresolved assignments');return {n:49,L,visited:meta.stats.reduce((s,r)=>s+r.visits,0),leaves:meta.count,planes:total,minimumBillionths:floor,fullInputs:full};
}
module.exports={verify};