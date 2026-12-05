import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyF3(rows,F,C){
 const n=8,idx=Array.from({length:n},(_,i)=>i),cyc=k=>(k%8+8)%8;
 const adj=(i,j)=>[3,4,5].includes(cyc(j-i));
 const frows=idx.map(i=>idx.reduce((m,j)=>m+((adj(i,j)?1:0)<<j),0));
 if(JSON.stringify(frows)!==JSON.stringify(F.target.adjacency))throw Error('F3 adjacency');
 const deletion=[0,2,2,4,-1,1,3,3];
 for(const i of idx)for(const j of idx)if(i!==4&&j!==4&&adj(i,j)&&![1,4].includes(Math.abs(deletion[i]-deletion[j])))throw Error('Deletion map');
 const H=[[0,1,2,3],[0,2,3,5]],types={};
 const signature=h=>[...h].sort((a,b)=>a-b).join(',');
 for(let k=0;k<16;k++){
   const h=[0,1,2,3].map(i=>i+4*((k>>i)&1)),key=signature(h),choices=[];
   for(let t=0;t<2;t++)for(let s of [1,-1])for(let r=0;r<8;r++)
     if(signature(H[t].map(i=>cyc(r+s*i)))===key)choices.push({type:t,sign:s,shift:r});
   if(!choices.length||new Set(choices.map(o=>o.type)).size!==1)throw Error('Transversal type');
   types[key]=choices[0];
 }
 const co=(i,form)=>idx.map(j=>{const d=cyc(j-i);if(form==='B')return d<4?1:0;return d===1||d===2?2:d===(form==='L'?0:3)?1:0;});
 const form=(terms)=>idx.map(j=>terms.reduce((t,[i,f,w])=>t+w*co(i,f)[j],0));
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 if(!eq(form([[0,'L',6],[1,'L',3],[2,'L',2],[2,'R',5]]),form([[0,'B',6],[1,'B',9],[2,'B',5]])))throw Error('First identity');
 if(!eq(form([[0,'L',3],[2,'R',2],[3,'L',2],[5,'R',3]]),[6,6,6,6,8,6,6,6]))throw Error('Second identity');
 for(const reg of F.maximal)for(let i=0;i<13;i++)for(let j=0;j<13;j++)
   if((reg.support>>i&1)&&(reg.support>>j&1)&&(rows[i]>>j&1)&&!adj(reg.labels[i],reg.labels[j]))throw Error('Original F3 edge');
 const isMap=(m,items)=>items.some(e=>(m&e.support)===m);
 let f3count=0,c5count=0,difference=0;
 for(let m=0;m<8192;m++){const f=isMap(m,F.maximal),c=isMap(m,C.maximal);if(c&&!f)throw Error('Inconsistent targets');if(f)f3count++;if(c)c5count++;if(f&&!c){difference++;
    for(const v of F.maximal)if((m&v.support)===m){const image=new Set(v.labels.filter((_,i)=>(m>>i)&1));if(image.size!==8)throw Error('Non-surjective F3-only support');}
 }}
 const integerGrids=[];
 for(const N of [8,10,12,16]){
   let count=0,allPositive=0,zeroWitnesses=0,nonzeroWitnesses=0;
   const a=Array(8).fill(0);
   function test(){
     count++;const floor=Math.min(...a);if(floor>0)allPositive++;
     let best=Infinity;
     for(let i=0;i<8;i++){const A=a[i],B=a[cyc(i+1)],D=a[cyc(i+2)],E=a[cyc(i+3)];
       if(2*(A+B+D)>=N){best=0;break;}
       if(2*(A+B+D+E)<N)continue;
       const residual=N-2*(A+B+D),residualBack=N-2*(B+D+E);
       if(residual<0||residual>2*E)throw Error('Forward half');
       best=Math.min(best,2*A*residual);
       if(residualBack>=0)best=Math.min(best,2*E*residualBack);
     }
     if(!Number.isFinite(best)||50*best>(2*N-floor)**2)throw Error('Minimum-coordinate sparse half '+a);
     if(best===0)zeroWitnesses++;else nonzeroWitnesses++;
   }
   function visit(i,left){if(i===7){a[i]=left;test();return;}for(let k=0;k<=left;k++){a[i]=k;visit(i+1,left-k);}}
   visit(0,N);integerGrids.push({total_mass:N,weightings:count,positive:allPositive,zeroWitnesses,nonzeroWitnesses});
 }
 if(f3count!==8072||c5count!==7638||difference!==434)throw Error('Support count');
 return {F3_adjacency:frows,deletion4_to_C5:deletion,dihedral_profiles:types,first_identity:form([[0,'B',6],[1,'B',9],[2,'B',5]]),second_identity:form([[0,'L',3],[2,'R',2],[3,'L',2],[5,'R',3]]),registered_maps:F.maximal.length,F3_covered:f3count,C5_covered:c5count,newly_strict:difference,grids:integerGrids};
}

const read = s => readFileSync(new URL(s,import.meta.url),'utf8');
const sha = s => createHash('sha256').update(s).digest('hex');
const graph = read('../../../c00-sharpness/C00PrimitiveGuard.lean');
const F = read('andrasfai-supports.json');
const C = read('cyclic-homomorphisms.json');
if(sha(graph)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(F)!=='bb1f731696054d8f2d23ef61f07866f7439e2485b228051b88be70610eb47b8d'||sha(C)!=='223b21d6b196ab5db5c8e39b6c9f0d6e5a364650544e13b919e124f745018d85')throw Error('Registered graph or source maps');
const rows=[...graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const receipt=verifyF3(rows,JSON.parse(F),JSON.parse(C));
if(JSON.stringify(receipt)!==JSON.stringify(JSON.parse(read('F3-defect.json'))))throw Error('Original receipts');
console.log(JSON.stringify(receipt,null,2));
