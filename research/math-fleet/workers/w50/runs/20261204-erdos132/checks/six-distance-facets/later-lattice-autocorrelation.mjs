import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function census(raw){
 const parsed=JSON.parse(raw);const lev=[1,3,4,7,9,12,13];
 const pts=parsed.sets.map(line=>line.points.map(([a,b])=>[Number(a),Number(b)]));
 const key=([x,y])=>`${x},${y}`;const norm=(x,y)=>x*x+x*y+y*y;
 const H=[];
 for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)if([0,1,3].includes(norm(a,b)))H.push([a,b]);
 const models=[H.concat([[-2,0],[-2,2],[0,-2]]),H.concat([[-2,0],[0,2],[2,-2]])];
 function canon(input){
   let orbit=[];for(let s=0;s<2;s++){let a=input.map(([u,v])=>s?[v,u]:[u,v]);for(let rot=0;rot<6;rot++){
     const v=a.slice().sort(([x,y],[z,w])=>x-z||y-w);const [p,q]=v[0];orbit.push(v.map(([x,y])=>[x-p,y-q].join(",")).join(";"));
     a=a.map(([x,y])=>[-y,x+y]);
   }}return orbit.sort()[0]
 }
 function displacements(shape){
   const live=new Set(shape.map(key));const values=new Map(),rows=new Map();
   const dx=Math.max(...shape.map(p=>p[0]))-Math.min(...shape.map(p=>p[0])),dy=Math.max(...shape.map(p=>p[1]))-Math.min(...shape.map(p=>p[1]));
   for(let a=0;a<=dx;a++)for(let b=-dy;b<=dy;b++){
     if(a===0&&b<=0)continue;
     const howMany=shape.filter(([u,v])=>live.has(key([u+a,v+b]))).length;
     if(!howMany)continue;let d=norm(a,b);values.set(d,(values.get(d)??0)+howMany);rows.set(key([a,b]),howMany);
   }
   if([...values.values()].reduce((a,b)=>a+b,0)!==shape.length*(shape.length-1)/2||values.size!==7||!lev.every(d=>values.has(d)))throw Error("frequency count");
   return {multiplicities:lev.map(d=>values.get(d)),rare:lev.filter(d=>values.get(d)<=shape.length),positive_displacements:rows.size};
 }
 const allKeys=pts.map(canon);
 if(new Set(allKeys).size!==15)throw Error("duplicate models");
 const parents=Object.fromEntries(allKeys.map(x=>[x,[]]));for(const [j,model] of models.entries())for(const [i,point] of model.entries()){
   const c=canon(model.filter((_,ix)=>ix!==i));if(!parents[c])throw Error("unlisted deletion "+i);parents[c].push({extremizer:j+1,removed:point})
 }
 const fifteen=pts.map((a,i)=>{const rec=displacements(a);if(lev.some((q,j)=>parsed.sets[i].census[q]!==rec.multiplicities[j]))throw Error("published mismatch");return {index:i,...rec,parents:parents[allKeys[i]]}});
 const sixteen=models.map((a,i)=>({extremizer:i+1,...displacements(a)}));
 const F=fifteen.filter(x=>x.parents.length===0);if(F.length!==1||F[0].multiplicities[0]!==30)throw Error("F");
 return {method:"Axial difference autocorrelation in one signed half-plane; independent translation and D6 canonicalization of every one-site deletion of E1 and E2.",source:"alonamit1729/planar-distance-sets@f60293a1805d5574a842e128c09d9d1d884dc78c:seven-distances/fifteen/result.json",source_git_blob:"93dc0f859fcef39af2b74940cb505f4f0b5ce8dc",squared_lengths:lev,exactly_three_rare:fifteen.filter(x=>x.rare.length===3).length,exactly_four_rare:fifteen.filter(x=>x.rare.length===4).length,minimum_unit_frequency:Math.min(...fifteen.map(r=>r.multiplicities[0])),maximum_unit_frequency:Math.max(...fifteen.map(r=>r.multiplicities[0])),nonextendible_index:F[0].index,number_of_extremizer_deletions:32,fifteen,sixteen}
}

const data = readFileSync(process.argv[2]);
const header = Buffer.from('blob ' + data.length + '\0');
const sourceBlob = createHash('sha1').update(header).update(data).digest('hex');
if (sourceBlob !== '93dc0f859fcef39af2b74940cb505f4f0b5ce8dc') throw Error('Wrong snapshot');
console.log(JSON.stringify(census(data.toString('utf8')), null, 2));
