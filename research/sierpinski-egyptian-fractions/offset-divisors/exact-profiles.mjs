// Rebuild the complete residue automaton and list representatives of the 41 finite profiles.
import {readFileSync} from 'node:fs';
const rows={1:[1,2,4,5,7,8,10,11,12],2:[1,2,4,5,8,10],7:[1,7,11],8:[1,2,4,8],10:[1,2,4,5,10,12],11:[1,7,11],12:[1,5,10,12]};
const label={1:1,2:2,4:3,5:5,7:7,8:11,10:13,11:17,12:19};
const representative={2:2,4:23,5:5,7:7,8:103,10:29,11:11,12:31};
const source=readFileSync(new URL('ExactRowCore.lean',import.meta.url),'utf8');
const cells=Array.from(source.matchAll(/=> ⟨(\d+),\[([\d,]+)\],(\d+),(\d+),(true|false),(\d+)⟩/g),
  m=>({row:+m[1],rs:m[2].split(',').map(Number),total:+m[3],tag:+m[4],pure:m[5]==='true',code:BigInt(m[6])}));
if(cells.length!==145)throw Error('Wrong state count');
let valid=0,invalid=0;
for(const s of cells)for(let q=0;q<19;q++) {
  const id=Number((s.code>>BigInt(8*q))%256n);
  if(id>=145) {
    const r=id-145;
    if(!s.rs.includes(r)||rows[s.row].includes(r*q%19))throw Error('Bad forbidden divisor');
    invalid++;
  } else {
    const z=cells[id], possible=new Set([...s.rs,...s.rs.map(a=>q*a%19)]);
    if(z.row!==s.row||z.total!==q*s.total%19||z.pure!==([1,7,11].includes(q)&&s.pure)||
       (z.tag!==0&&(s.tag===0||z.tag!==s.tag*(label[q]??1)))||!z.rs.every(a=>possible.has(a)))
      throw Error('Bad retained state');
    valid++;
  }
}
const examples={};
for(const row of Object.keys(rows)){
  const vals=new Set(cells.filter(s=>s.row==row&&s.total==row&&!s.pure).map(s=>s.tag));
  examples[row]=[];
  for(const value of vals){
    let v=value;const residues=[];
    for(const [r,z] of Object.entries(label))if(z!==1)while(v%z===0){residues.push(+r);v/=z;}
    if(v!==1)throw Error('Bad prime encoding');
    const fs=residues.map(r=>representative[r]),n=fs.reduce((a,b)=>a*b,1),divs=[];
    if(n%19!=row)throw Error('Wrong endpoint');
    for(let d=1;d*d<=n;d++) if(n%d===0){divs.push(d);if(d*d!==n)divs.push(n/d);}
    if(!divs.every(d=>rows[row].includes(d%19)))throw Error('Bad positive divisor in example');
    examples[row].push({residues,prime_factors:fs,n,divisor_count:divs.length});
  }
  examples[row].sort((a,b)=> {
    for(let i=0;i<Math.min(a.residues.length,b.residues.length);i++)
      if(a.residues[i]!==b.residues[i])return a.residues[i]-b.residues[i];
    return a.residues.length-b.residues.length;
  });
}
console.log(JSON.stringify({states:cells.length,transitions:valid+invalid,valid,invalid,final_profiles:examples},null,2));
