'use strict';
const {solveModel}=require('./exposed-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const fs=require('node:fs'),path=require('node:path');

function bottomRows(limit){
 const key=(a,b)=>a+','+b;
 let frontier=[[0,1]],seen=new Set(['0,1']),maximum=1,records=[];
 for(let k=0;k<=limit;k++){
  records.push([k,seen.size,maximum]);
  if(k===limit)break;
  const next=[];
  for(const [a,b] of frontier)for(let [c,d] of [[b,-a],[a,b+a],[a,b-a]]){
   if(c<0||(!c&&d<0)){c=-c;d=-d;}
   const id=key(c,d);if(seen.has(id))continue;
   seen.add(id);next.push([c,d]);maximum=Math.max(maximum,Math.abs(c),Math.abs(d));
  }
  frontier=next;
 }
 return records;
}
function verify(maxPaired=21) {
 const table=solveModel(3,21,4).profile;
 const rows=bottomRows(21);
 if(rows[21][1]!==35422||rows[21][2]!==469)throw Error('row-height certificate');
 const tight=[];
 for(let m=2;m<=42;m+=2)for(const s of [2,4]){
  if(s>m)continue;
  const p=(m-s)/2;
  for(let j=0;2*j<=p;j++){
   const bound=2*table[j][s/2]+table[p-2*j][0];
   if(bound>=2*m)continue;
   if(p!==2*j||2*j+1>21||bound+2*s<2*m)throw Error('unrepaired reflected case');
   tight.push([m,s,j,2*m-bound]);
  }
 }
 const classes=[],exceptional=[];
 const {exceptionalPair}=require('./near-component-pairs.cjs');
 for(let q=17;q<=maxPaired;q++){
  function split(remaining,largest,sum,parts=[]){
   if(!remaining){if(sum<2*q){const exceptions=['13,6','14,6','13,8','15,6','16,5'];if(!exceptions.includes(parts.join())||sum!==2*q-1)throw Error('unclassified disconnected obstruction');exceptional.push(exceptionalPair(...parts));}return;}
   for(let v=1;v<=Math.min(remaining,largest);v++)split(remaining-v,v,sum+table[v][0]/2,[...parts,v]);
  }
  split(q,q-1,0);
  const shards=q===21?5:1;
  let enumerated=0,expected=0;
  for(let shard=0;shard<shards;shard++){
   const cert=enumerateCandidates(q,false,{shards,shard});
   if(cert.both||cert.mtr+2>=1025||!cert.exposed)throw Error('potential left conjugates');
   delete cert.bad;delete cert.owned;classes.push({shard,...cert});
   enumerated+=cert.included;expected=cert.count;
  }
  if(enumerated!==expected)throw Error('incomplete deterministic shape partition');
 }
 const archive=fs.readFileSync(path.resolve(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv'),'utf8');
 const hist=archive.trim().split('\n').slice(1).map(line=>line.split(',').map(Number));
 if(hist.length!==1023||hist.some((a,i)=>a[0]!==i+2))throw Error('incomplete census');
 if(hist.some(a=>a[0]>=4&&a.at(-1)<=42&&a.at(-1)>a.at(-2)))throw Error('finite counterexample');
 return {rows:rows.at(-1),tight,classes,exceptional,baseUnderCutoff:hist.filter(a=>a[0]>=4&&a.at(-1)<=2*maxPaired).length};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={bottomRows,verify};
