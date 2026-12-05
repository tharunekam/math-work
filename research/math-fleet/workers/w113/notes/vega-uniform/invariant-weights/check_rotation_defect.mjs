import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function rotationDefectForFaces(faces,rot) {
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),rat=(a,b)=>{if(b<0){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
 const det=m=>{const d=m.length;if(d===0)return 1;if(d===1)return m[0][0];return m[0].reduce((s,x,i)=>s+(-1)**i*x*det(m.slice(1).map(r=>r.filter((_,j)=>i!==j))),0)};
 const findCombinations=(a,k,f,s=0,chosen=[])=>{if(k===0){f(chosen);return}for(let j=s;j<=a.length-k;j++)findCombinations(a,k-1,f,j+1,chosen.concat([a[j]]))};
 const V=rot.map((_,i)=>i),results=[];let global=[1,1],allVertices=0;
 for(const [mask,parts] of faces){
  const d=parts.reduce((s,p)=>s+p.length-1,0),L=V.map(()=>Array(d+1).fill(0));let pos=1;
  for(const p of parts){L[p[0]][0]=1;for(const v of p.slice(1)){L[v][pos]=1;L[p[0]][pos]=-1;pos++}}
  const diff=V.map(i=>L[i].map((x,j)=>x-L[rot[i]][j]));
  const walls=new Map;for(const a of [...L,...diff]){
   if(a.slice(1).every(x=>!x))continue;const g=a.reduce((s,x)=>gcd(s,x),0)*Math.sign(a.find(x=>x!==0));const normal=a.map(x=>x/g);walls.set(normal.join(','),normal);
  }
  let best=[10,1],pts=new Map,mode=new Map;
  findCombinations([...walls.values()],d,H=>{
   const mat=H.map(h=>h.slice(1)),rhs=H.map(h=>-h[0]);let den=det(mat);if(!den)return;
   let num=Array.from({length:d},(_,j)=>det(mat.map((r,i)=>r.map((x,k)=>k===j?rhs[i]:x))));if(den<0){den=-den;num=num.map(x=>-x)}
   const vector=f=>f[0]*den+f.slice(1).reduce((s,x,i)=>s+x*num[i],0);
   const x=L.map(vector);if(x.some(a=>a<0))return;
   const div=x.reduce((s,a)=>gcd(s,a),den);const w=x.map(a=>a/div),wden=den/div,key=w.join(',')+'/'+wden;
   if(pts.has(key))return;pts.set(key,1);
   const val=rat(diff.reduce((s,k)=>s+Math.abs(vector(k)),0),10*den),cmp=val[0]*best[1]-best[0]*val[1];
   if(cmp<0){best=val;mode.clear()}if(cmp<=0)mode.set(key,{x:w,den:5*wden});
  });
  if(!pts.size||!mode.size)throw Error('empty polyhedral family');
  if(best[0]*global[1]<global[0]*best[1])global=best;
  allVertices+=pts.size;results.push({mask,d,vertices:pts.size,minimum:best,minimizingVertices:[...mode.values()]});
 }
 return {global,allVertices,results};
}

function recheckSeparation(rows,cutData) {
 const V=rows.map((_,i)=>i);
 const rot=cutData.rotation;if(V.some(i=>V.some(j=>((rows[i]>>j)&1)!==((rows[rot[i]]>>rot[j])&1))))throw Error('rotation');
 const all=[];
 for(let m=0;m<8192;m++){
   const by=new Map;for(const i of V)if(m>>i&1){const k=rows[i]&m;const group=by.get(k)??[];group.push(i);by.set(k,group)}
   const classes=[...by.values()],reps=classes.map(c=>c[0]);if(reps.length===5&&reps.every(i=>reps.filter(j=>rows[i]>>j&1).length===2))all.push([m,classes]);
 }
 const faces=all.filter(([m])=>!all.some(([n])=>m!==n&&(m&n)===m));
 if(all.length!==324||faces.length!==42||cutData.cuts.length!==42)throw Error('face census');
 for(let k=0;k<faces.length;k++){const [m,P]=faces[k],[f,u,claimed]=cutData.cuts[k];if(f!==m)throw Error('face order');
   const val=P.reduce((s,C)=>s+Math.min(...C.map(i=>(u>>i&1)-(u>>rot[i]&1))),0);
   if(val!==claimed||val<2)throw Error('cut certificate');
 }
 const w=[0,1,1,0,2,2,2,1,0,0,1,0,0],u=[0,1,1,0,2,1,1,1,1,1,1,0,0];
 if(!u.every((x,i)=>x===u[rot[i]])||V.reduce((s,i)=>s+Math.abs(w[i]-w[rot[i]]),0)!==8||V.reduce((s,i)=>s+Math.abs(w[i]-u[i]),0)!==4)throw Error('joint extremizer');
 if(!faces.find(([m])=>m===1270)[1].every(C=>C.reduce((s,i)=>s+w[i],0)===2))throw Error('balance');
 const audit=rotationDefectForFaces(faces,rot),counts={};for(const c of audit.results){const key=c.minimum.join('/');counts[key]=(counts[key]??0)+1}
 if(audit.allVertices!==242||audit.global.join('/')!=='2/5'||counts['2/5']!==26||counts['3/5']!==8||counts['7/10']!==4||counts['4/5']!==4)throw Error('face minimum profile');
 return {balancedSupports:all.length,maximalFaces:faces.length,lowerCuts:cutData.cuts.length,vertices:audit.allVertices,faceMinima:counts,minimumRotationDefect:'2/5',minimumDistanceToInvariant:'1/5'};
}

const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const guard=read('../../c00-sharpness/C00PrimitiveGuard.lean');
if(createHash('sha256').update(guard).digest('hex')!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('registered graph');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const data=JSON.parse(read('rotation-cut-certificate.json'));
console.log(JSON.stringify(recheckSeparation(rows,data),null,2));
