'use strict';
const {geometry}=require('./eight-core-observers.js');
const {bank}=require('./four-old-quadratic-pins.js');
function packed(word,solution){
 const g=geometry(word,solution),B=bank(g);if(B.irr.length)throw Error('indeterminate radical');
 const tags=new Map(),old=new Set(g.L.map(g.F.key)),tag=k=>{if(old.has(k))return 0;if(!tags.has(k))tags.set(k,tags.size+1);return tags.get(k);},bit=t=>t?1n<<BigInt(t-1):0n;
 const sp=B.used.map(c=>c.reduce((v,k)=>v|bit(tag(k)),0n)),rows=[],upper=[],N=sp.length;
 for(let j=0;j<N;j++){let row=0n,ng=0n;for(let k=0;k<N;k++){const v=j===k?0:tag(g.F.key(g.dist(B.V[j],B.V[k])));if(v>=64)throw Error('tag overflow');
   row|=BigInt(v)<<(6n*BigInt(k));if(k>j&&(sp[j]|sp[k]|bit(v)).toString(2).replaceAll('0','').length<=3)ng|=1n<<BigInt(k);
  }rows.push(row);upper.push(ng);
 }return [sp,rows,upper].map(a=>a.map(String));
}
function check(source,i,word,s){const line=source.split('\n').find(l=>l.startsWith('def table'+i+' ')),data=[...line.matchAll(/\[([0-9,]+)\]/g)].map(m=>m[1].split(','));
 if(JSON.stringify(data)!==JSON.stringify(packed(word,s)))throw Error('Lean input table mismatch '+i);return true;
}
module.exports={check};if(require.main===module){const fs=require('fs'),path=require('path');const p=JSON.parse(fs.readFileSync(process.argv[2])).patterns,s=JSON.parse(fs.readFileSync(process.argv[3])).by_pattern;
 for(const i of [188,494,495]){check(fs.readFileSync(path.join(__dirname,'native-four-old','FourOldPacked'+i+'.lean'),'utf8'),i,p[i],s[i].solutions[0]);console.log(i+' exact');}}
