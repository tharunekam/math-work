import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';

const folder=dirname(fileURLToPath(import.meta.url));
const get=name=>readFileSync(join(folder,name),'utf8');
const array=s=>s.slice(1,-1).split(',').filter(Boolean).map(BigInt);
const nibble=(word,i)=>Number((word>>BigInt(4*i))&15n);
const bit=(word,i)=>((word>>BigInt(i))&1n)!==0n;
const maskset=(word,n)=>Array.from({length:n},(_,j)=>j).filter(j=>bit(word,j));
let quartets=0,compatible=0,excess=0,pairs=0,models=0;
for(let pg=0;pg<94;pg++){
  const n=String(pg).padStart(2,'0');
  const snapshots=[...get('NineQuartetPage'+n+'.lean').matchAll(/def row(\d+) : Table :=\s*⟨(\d+),(\d+),(\[[^\]]*\]),(\[[^\]]*\]),(\[[^\]]*\]),\s*(\[[^\]]*\])⟩/g)];
  const masks=[...get('NineTenPage'+n+'.lean').matchAll(/def cover(\d+) : Covers := ⟨(\[[^\]]*\]),(\[[^\]]*\])⟩/g)];
  if(snapshots.length!==5||masks.length!==5)throw Error('incomplete page '+n);
  for(let a=0;a<5;a++){
    const [,id,,nn,p,, ,flags]=snapshots[a], [ ,ident,table,data]=masks[a];
    if(id!==ident)throw Error('model mismatch');
    const mat=array(p),cert=array(flags),dict=array(table),addr=array(data),nNew=Number(nn);
    if(dict.length>17)throw Error('dictionary cardinality exceeded');
    let pos=0;models++;
    for(let l=0;l<nNew;l++)for(let k=0;k<l;k++)for(let j=0;j<k;j++)for(let i=0;i<j;i++,pos++){
      const indices=[0,1,2,3,4,5,6,7,8,9+i,9+j,9+k,9+l];
      const active=new Set();
      for(let b=1;b<13;b++)for(let a=0;a<b;a++)active.add(nibble(mat[indices[a]],indices[b]));
      quartets++;
      const high=bit(cert[Math.floor(pos/32)],13*(pos%32)+12);
      if(high!==(active.size>7))throw Error('wrong mode '+id+' '+pos);
      if(high){excess++;continue}
      compatible++;
      const tok=Number((addr[Math.floor(pos/64)]>>BigInt(5*(pos%64)))&31n);
      const code=dict[tok];if(code===undefined)throw Error('missing mask '+id+' '+pos);
      const excluded=maskset(code&8191n,13),labels=maskset(code>>13n,16);
      if(excluded.length!==3||labels.length>6)throw Error('invalid card '+id+' '+pos);
      const rows=indices.filter((_,v)=>!excluded.includes(v));
      for(let b=1;b<10;b++)for(let a=0;a<b;a++){
        pairs++;
        if(!labels.includes(nibble(mat[rows[a]],rows[b])))throw Error('invalid edge '+id+' '+pos);
      }
    }
  }
}
if(models!==470||quartets!==243492||compatible!==42811||excess!==200681||pairs!==1926495)
  throw Error('wrong totals');
console.log(JSON.stringify({status:'PASS',models,quartets,compatible,excess,within_ten_edges_checked:pairs}));
