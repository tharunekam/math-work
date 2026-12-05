import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyFractionalSpectrum(rows,cert,C,F){
 const V=rows.map((_,i)=>i),subset=(s,m)=>(s&m)===s,pop=n=>n?1+pop(n&(n-1)):0;
 const independent=m=>V.every(i=>!(m>>i&1)||!(m&rows[i]));
 const all=Array.from({length:8192},(_,i)=>i),I=all.filter(independent);
 const integer=x=>Number.isSafeInteger(x)&&x>=0&&x<=8192;
 let lowerTotal=0,upperTotal=0,lowerChecks=0,upperChecks=0;
 for(const [k,cl] of cert.classes.entries()){
    const [u,v]=cl.value.split('/').map(Number);
    if(k){const [a,b]=cert.classes[k-1].value.split('/').map(Number);if(a*v>=b*u)throw Error('Order of bounds');}
    for(const [m,d,values] of cl.lower){
      const vi=V.filter(i=>m>>i&1);
      if(!(0<m&&m<8192&&integer(d)&&d>0&&values.length===vi.length&&values.every(integer)))throw Error('Lower weights');
      if(values.reduce((a,b)=>a+b,0)*v!==d*u)throw Error('Lower objective');
      for(let s of I){if(vi.reduce((a,i,j)=>a+((s>>i&1)?values[j]:0),0)>d)throw Error('Independent set inequality');lowerChecks++;}
      lowerTotal++;
    }
    for(const [m,d,sets] of cl.upper){
      if(!(0<m&&m<8192&&integer(d)&&d>0))throw Error('Upper data');
      for(const [s,y] of sets)if(!integer(y)||!y||!subset(s,m)||!independent(s))throw Error('Upper coloring');
      for(const i of V)if(m>>i&1){if(sets.reduce((a,[s,y])=>a+((s>>i&1)?y:0),0)<d)throw Error('Uncovered original vertex');upperChecks++;}
      if(sets.reduce((a,[s,y])=>a+y,0)*v!==d*u)throw Error('Upper objective');upperTotal++;
    }
 }
 const cyclePairs=[3,12,17,6,24];
 for(let i=0;i<5;i++)if(cyclePairs[i]&cyclePairs[(i+1)%5])throw Error('C5 embedding');
 const P=C.maximal.map(k=>({mask:k.support,pairs:k.labels.map(a=>a<0?0:cyclePairs[a])})).concat(cert.petersen_additional_maximal_maps);
 for(const g of P){
    if(g.pairs.length!==13||V.some(i=>(g.mask>>i&1)?pop(g.pairs[i])!==2||g.pairs[i]>=32:g.pairs[i]!==0))throw Error('Five-color pair');
    for(const i of V)for(const j of V)if((g.mask>>i&1)&&(g.mask>>j&1)&&(rows[i]>>j&1)&&(g.pairs[i]&g.pairs[j]))throw Error('Petersen edge');
 }
 const spectrum={},conditional={},eightThirdsExceptions=[];
 let petersen=0,cycle=0,f3=0,c5Extra=0;
 for(let m of all){let v='0/1';
   if(m){
     const lo=cert.classes.map((c,j)=>c.lower.some(([s])=>subset(s,m))?j:-1).reduce((a,b)=>Math.max(a,b),-1);
     const hi=cert.classes.findIndex(c=>c.upper.some(([s])=>subset(m,s)));
     if(lo<0||hi<0||lo!==hi)throw Error('Unmatched original fractional bounds '+m);
     v=cert.classes[lo].value;
   }
   const pet=P.some(x=>subset(m,x.mask)),c5=C.maximal.some(x=>subset(m,x.support)),and=F.maximal.some(x=>subset(m,x.support));
   let [a,b]=v.split('/').map(Number);if(pet!==(2*a<=5*b))throw Error('Five-pair threshold '+m);
   if(and&&3*a>8*b)throw Error('F3 threshold');
   if(v==='8/3'&&!and)eightThirdsExceptions.push(m);
   if(c5&&!pet||pet&&!and)throw Error('Physical inclusion');
   if(pet)petersen++;if(c5)cycle++;if(and)f3++;if(pet&&!c5)c5Extra++;
   spectrum[v]=(spectrum[v]||0)+1;
   const label=c5?'C5':pet?'Petersen-only relative to C5':and?'F3-only relative to Petersen':'outside F3';
   if(!conditional[label])conditional[label]={};conditional[label][v]=(conditional[label][v]||0)+1;
 }
 if(JSON.stringify(eightThirdsExceptions)!==JSON.stringify(cert.f3_obstructed_fractional_eight_thirds))throw Error('Exact exceptional list');
 return{original_masks:8192,independent_sets:I.length,lower_certificates:lowerTotal,upper_certificates:upperTotal,lower_inequalities:lowerChecks,upper_vertex_cover_checks:upperChecks,
  spectrum,conditional,Petersen_mappable:petersen,C5_mappable:cycle,F3_mappable:f3,additional_Petersen:c5Extra,exact_F3_obstructions_with_chi_f_8_3:eightThirdsExceptions};
}

const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const graph=read('../../../c00-sharpness/C00PrimitiveGuard.lean'),map5=read('cyclic-homomorphisms.json'),map8=read('andrasfai-supports.json'),cert=read('fractional-spectrum-certificates.json');
if(sha(graph)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(map5)!=='223b21d6b196ab5db5c8e39b6c9f0d6e5a364650544e13b919e124f745018d85'||sha(map8)!=='bb1f731696054d8f2d23ef61f07866f7439e2485b228051b88be70610eb47b8d'||sha(cert)!=='8ca2b57c853067486500bf9172810f593b1266ca60ab0fda3e361f0db506cd55')throw Error('Original input digest');
const rows=[...graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const v=verifyFractionalSpectrum(rows,JSON.parse(cert),JSON.parse(map5),JSON.parse(map8));
if(JSON.stringify(v)!==JSON.stringify(JSON.parse(read('fractional-spectrum.json'))))throw Error('Original spectrum');
console.log(JSON.stringify(v,null,2));
