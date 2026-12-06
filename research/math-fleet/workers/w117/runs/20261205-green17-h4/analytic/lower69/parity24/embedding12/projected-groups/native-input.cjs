'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {readInputs}=require('./catalogue-blockers.cjs'),{exactRegion}=require('./region.cjs');
function floorRows(n,k,bounds=[]){const rows=[],gate=(i,j)=>j===0?1950:i===0?1951:140+(i-1)*13+j-1;function add(row){const a=[...new Set(row)];if(!a.some(l=>a.includes(-l)))rows.push(a)}
for(let d=1;2*d<n;d++)for(let a=0;a+2*d<n;a++)add([-a-1,-a-d-1,-a-2*d-1]);for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++)add(Array.from({length:17},(_,j)=>1+a+j*d));
for(let i=1;i<=n;i++)for(let j=1;j<=k+1;j++){const z=gate(i,j),a=gate(i-1,j),b=gate(i-1,j-1);add([-a,z]);add([-i,-b,z]);add([-z,a,i]);add([-z,a,b])}
for(const [w,b]of bounds)for(let i=0;i+w<=n;i++)for(let j=0;j<=k;j++)add([-gate(i,j),j+b<=k+1?gate(i+w,j+b):1951]);add([1950]);add([-1951]);add([-gate(n,k+1)]);return rows}
function build(label,dir){let rows,profiles=null;
 if(label==='pure133')rows=floorRows(133,10);
 else {const known=label.split('-').map(Number);if(known.some((n,i)=>!Number.isInteger(n)||n<0||n>=139||(i&&n<=known[i-1])))throw Error('invalid prefix');
   const {patterns}=readInputs(),local=patterns.filter(p=>!p.includes(138)),q=exactRegion(local,known);rows=q.rows;profiles=q.picks.length}
 fs.mkdirSync(dir,{recursive:true});const source='p cnf 1951 '+rows.length+'\n'+rows.map(c=>c.join(' ')+' 0').join('\n')+'\n';fs.writeFileSync(path.join(dir,'input.cnf'),source);
 const receipt={label,variables:1951,rows:rows.length,profiles,sha256:crypto.createHash('sha256').update(source).digest('hex')};fs.writeFileSync(path.join(dir,'input.json'),JSON.stringify(receipt,null,2)+'\n');console.log(JSON.stringify(receipt))}
if(require.main===module)build(process.argv[2],process.argv[3]);module.exports={floorRows,build};
