import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function checkFibreDensities(rows,records){
 const V=rows.map((_,i)=>i),C=[0,1,2,3,4],gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const edges=V.flatMap(i=>V.filter(j=>j>i&&(rows[i]>>j&1)).map(j=>[i,j]));
 const plus=(a,b)=>[a[0]*b[1]+a[1]*b[0],a[1]*b[1]],le=(a,b)=>a[0]*b[1]<=a[1]*b[0];
 let count=0,proper=0,onto=0,zeroDensity=0,positiveDensity=0,lifts=0,missing=0,weighted=0;
 for(let m=1;m<8192;m++){
   const map=records.find(v=>(m&v.support)===m);if(!map)continue;count++;
   const groups=C.map(c=>V.filter(i=>(m>>i&1)&&map.labels[i]===c));
   if(groups.some(g=>g.length===0)){proper++;continue;}onto++;
   for(const W of [[100,100,100,100,100],[98,105,91,102,104],[70,110,83,113,124]]){
    const u=V.map(i=>BigInt(1+(3*i+m)%5)),s=groups.map(g=>g.reduce((t,i)=>t+u[i],0n)),D=s.reduce(lcm,1n);
    const A=W.map(a=>BigInt(a)*D),N=A.reduce((a,b)=>a+b,0n),w=V.map(i=>(m>>i&1)?u[i]*A[map.labels[i]]/s[map.labels[i]]:0n);
    const e=C.map(c=>groups[c].reduce((tot,i)=>tot+groups[(c+1)%5].reduce((b,j)=>b+(rows[i]>>j&1?w[i]*w[j]:0n),0n),0n));
    const frac=C.map(c=>[e[c],A[c]*A[(c+1)%5]]),varNum=C.reduce((t,i)=>t+(5n*(A[i]+A[(i+2)%5])-2n*N)**2n,0n);
    const bound=[5n*N*N-varNum,250n*N*N],ideal=[],actual=[];
    for(const i of C){const j=(i+2)%5,r=N/2n-A[i]-A[j];if(r<=0n)throw Error('Nonlight test grid');
      for(let rev of [0,1]){
       const pivot=(i+(rev?4:3))%5,full=rev?i:j,edge=rev?pivot:j,P=A[pivot];
       if(r>P)throw Error('Infeasible quotient');
       const x=V.map(v=>map.labels[v]===i||map.labels[v]===j?w[v]*P:map.labels[v]===pivot?w[v]*r:0n);
       if(x.reduce((a,b)=>a+b,0n)*2n!==N*P||x.some((a,v)=>a<0n||a>w[v]*P))throw Error('Raw physical lift');
       const en=edges.reduce((a,[v,q])=>a+x[v]*x[q],0n);
       if(en!==e[edge]*P*r)throw Error('Original missing-edge product');
       ideal.push(A[full]*r);actual.push([en,(N*P)**2n]);lifts++;
      }
    }
    if(ideal.reduce((t,v)=>t+v,0n)*bound[1]!==bound[0]*10n*N*N)throw Error('Variance identity');
    const least=actual.reduce((a,b)=>le(a,b)?a:b);
    if(e.some(x=>x===0n)){if(least[0]!==0n)throw Error('Missing class pair');zeroDensity++;}
    else{
      const den=frac.reduce((t,[a,b])=>plus(t,[b,a]),[0n,1n]),hm=[5n*den[1],den[0]];
      if(!le(least,[hm[0]*bound[0],hm[1]*bound[1]]))throw Error('Harmonic bound');
      positiveDensity++;
    }
    if(frac.some(([a,b])=>a<b)){missing++;
      const alpha=w.filter(v=>v>0n).reduce((a,b)=>a<b?a:b);
      if(!le(least,[5n*N*N-4n*alpha*alpha,250n*N*N]))throw Error('Positive original minimum-weight deficit');
    }
    weighted++;
   }
 }
 if(count!==7637||weighted!==onto*3||lifts!==10*weighted||edges.length!==28)throw Error('support census');
 return {nonempty_mapped_supports:count,proper_images:proper,onto_images:onto,underlying_original_edges:edges.length,weight_cases:weighted,actual_original_lifts:lifts,zero_density_cases:zeroDensity,positive_density_cases:positiveDensity,missing_edge_deficit_cases:missing};
}

const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const graph=read('../../../c00-sharpness/C00PrimitiveGuard.lean'), maps=read('cyclic-homomorphisms.json');
const sha=s=>createHash('sha256').update(s).digest('hex');
if(sha(graph)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(maps)!=='223b21d6b196ab5db5c8e39b6c9f0d6e5a364650544e13b919e124f745018d85')throw Error('Registered inputs');
const rows=[...graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const result=checkFibreDensities(rows,JSON.parse(maps).maximal);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read('fibre-density-checks.json'))))throw Error('Whole-family lift count');
console.log(JSON.stringify(result,null,2));
