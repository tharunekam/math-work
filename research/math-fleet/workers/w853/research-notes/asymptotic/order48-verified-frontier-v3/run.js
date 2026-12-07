'use strict';
function reconcile(root,read){
 const anchor=read(root+'/baseline/coverage.json');
 if(anchor.n!==48||String(anchor.naturalUpperTrillionths)!=='1193386972819')throw Error('baseline identity');
 const G=BigInt(anchor.naturalUpperTrillionths),have=new Set(),records=[];
 for(let L=2;L<118;L+=2)if(!anchor.openEvenEnergies.includes(L))have.add(L);
 const list=read(root+'/added.json');
 for(const [key,kind] of Object.entries(list)){
  const L=Number(key),p=root+'/energy-'+key;
  if(have.has(L)||!Number.isSafeInteger(L)||L%2||L<2||L>=118)throw Error('duplicate or unrecognized energy '+key);
  if(kind==='graph'){
   const closed=read(p+'/closure.json'),en=read(p+'/terminal.json'),s=read(p+'/scalar.json');
   if(s.n!==48||s.L!==L||!closed.covered||closed.leaves!==en.words.length||BigInt(closed.minimum)<=0n)throw Error('unclosed finite graph');
   records.push({L,kind,count:en.words.length,minimum:closed.minimum});
  }else if(kind==='spectral'){
   const sc=read(p+'/scope.json'),r=read(p+'/ledger.json');
   if(sc.n!==48||sc.L!==L||sc.claimedWhole!==true||r.length!==16)throw Error('spectral scope');
   let at=0,count=0,lower=Infinity;
   for(const [i,g] of r.entries()){if(g.i!==i)throw Error('coarse index');for(const [a,b,v,,pass]of g.cells){if(a!==at||b<=a||!pass||BigInt(v)*100000n<=G)throw Error('open cell');at=b;lower=Math.min(lower,v);count++;}}
   if(at!==682089)throw Error('frontier');records.push({L,kind,count,minimum:lower,marginTrillionths:String(BigInt(lower)*100000n-G)});
  }else throw Error('method');
  have.add(L);
 }
 const open=[];for(let L=2;L<118;L+=2)if(!have.has(L))open.push(L);
 return {n:48,naturalUpperTrillionths:String(G),lowThrough:open.length?open[0]-2:null,highFrom:open.length?open.at(-1)+2:2,openEvenEnergies:open,additional:records,fixedFiniteCaseCount:have.size,capacityFrom:118};
}
module.exports={reconcile};
if(require.main===module){
 const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict'),read=f=>JSON.parse(fs.readFileSync(f,'utf8')),dir=__dirname,dirs=['baseline',...Object.keys(read(p.join(dir,'added.json'))).map(v=>'energy-'+v)];
 if(process.argv.includes('--full'))for(const k of dirs){const r=require('node:child_process').spawnSync(process.execPath,['run.js',k==='baseline'?'--full':'--full-inputs'],{cwd:p.join(dir,k),stdio:'inherit'});if(r.status!==0)throw Error(k);}
 const r=reconcile(dir,read);assert.deepEqual(r,read(p.join(dir,'coverage.json')));console.log(JSON.stringify(r));
}
