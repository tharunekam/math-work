function replayNativeFragmentClosure(catalogue,records,forbidden){
 const n=2187; const insist=(v,msg)=>{if(!v)throw Error("native fragment verifier: "+msg)};
 const sum=(a,b)=>{let out=0,place=1;for(let j=0;j<7;j++){out+=((a%3+b%3)%3)*place;a=Math.floor(a/3);b=Math.floor(b/3);place*=3;}return out;};
 const neg=x=>sum(x,x),diff=(x,y)=>sum(x,neg(y)),axis=(x,y)=>{const d=diff(x,y);return Math.min(d,neg(d))},rep=x=>axis(0,x);
 const orbit=(d,t)=>Array.from(new Set([d,rep(sum(d,t)),rep(diff(d,t))])).sort((a,b)=>a-b);
 const original=new Map([[1,0]]);const point=(i,h)=>catalogue.rows[i].reduce((out,v)=>3*out+v,0)*3+(catalogue.phases[i]+h)%3;
 for(const [i,j,k] of catalogue.specification){
  const a=point(i,0),b=point(j,0),c=point(k,1),t=sum(a,sum(b,c));for (const d of [axis(a,b),axis(a,c),axis(b,c)]){insist(!original.has(d),'duplicate original axis');original.set(d,t);}
 }
 insist(original.size===109,'original orbit count');const isForbidden=(d,t)=>Boolean((forbidden[(d*n+t)>>3]>>((d*n+t)&7))&1);
 const results=[];
 for(const packet of records){
  const D=new Map(original),putLine=(d,t)=>{const arms=orbit(d,t);if(arms.some(e=>D.has(e)&&D.get(e)!==t))return false;for(const e of arms)D.set(e,t);return true;};
  const r=packet.geometry,known=packet.native_premises;
  insist(known.start===r.d*n+r.t,'incorrect antecedent');
  for(const code of [known.start,...known.previous,...known.new_signed])insist(putLine(Math.floor(code/n),code%n),'incompatible starting premises');
  const hull=(seed,limit=28)=>{const H=new Set(seed);let previous=0;while(previous!==H.size&&H.size<limit){previous=H.size;const pts=Array.from(H).sort((a,b)=>b-a);for(const a of pts)for(const b of pts){if(a<=b)continue;const t=D.get(axis(a,b));if(t!==undefined)H.add(diff(t,sum(a,b)));if(H.size>=limit)return H;}}return H;};
  const getFrag=(k,shift)=>{const f=r.shapes[k];insist(f!==undefined,'missing source shape');return f.points.map(x=>sum(shift,x));};
  for(const f of Object.values(r.shapes||{})){
   const h=hull(f.seed);insist(new Set(f.seed).size===3&&h.size>=4&&h.size<28&&f.points.length===h.size&&new Set(f.points).size===h.size&&f.points.every(x=>h.has(x)),'invalid noncollinear fragment');
  }
  let terminal=false,joins=0,gluings=0;const implied=[];
  for(const candidate of r.forced||[]){
   const [left,right]=candidate.source.map(pair=>getFrag(...pair)),intersection=left.filter(x=>right.includes(x)),common=new Set([...left,...right]);
   const tri=candidate.triple;insist(new Set(tri).size===3&&tri.every(x=>intersection.includes(x)),'proposed common line');
   for(const step of candidate.proof.steps){
    if(step.join){const [a,b,d,t,c]=step.join;insist(a!==b&&common.has(a)&&common.has(b)&&d===axis(a,b)&&D.get(d)===t&&c===diff(t,sum(a,b)),'false signed join');common.add(c);joins++;continue;}
    const pts=getFrag(step.fragment,step.shift);const meet=pts.filter(x=>common.has(x));let proved=meet.length>3;
    if(!proved&&meet.length===3){const total=meet.reduce(sum,0);proved=meet.some((x,i)=>{const d=axis(x,meet[(i+1)%3]);return (D.has(d)&&D.get(d)!==total)||isForbidden(d,total);});}
    insist(proved,'insufficient intersection for gluing');pts.forEach(x=>common.add(x));gluings++;
   }
   insist(common.size>=28,'equal-plane hypothesis does not exceed capacity');if(intersection.length>3)terminal=true;
   const actual=tri.reduce(sum,0),arms=tri.map((x,i)=>axis(x,tri[(i+1)%3]));insist(actual===candidate.total,'incorrect common line total');implied.push(Math.min(...arms)*n+actual);
  }
  for(const i of implied){const d=Math.floor(i/n),t=i%n;if(!putLine(d,t)||orbit(d,t).some(x=>isForbidden(x,t)))terminal=true;}
  if(r.end==='primitive-overflow'){insist(hull(r.seed).size>=28,'primitive overflow');terminal=true;}
  if(r.secondary_overflow_seed){insist(hull(r.secondary_overflow_seed).size>=28,'secondary overflow');terminal=true;}
  insist(terminal===packet.audit.terminal,'terminal classification disagreement');insist([...implied].sort().join() === [...packet.audit.implied].sort().join(),'implied signed literals differ');results.push({d:r.d,t:r.t,terminal,implied,joins,gluings,oversize_after_signed_inference:!!r.secondary_overflow_seed});
 }
 return results;
}
import {readFileSync} from "node:fs";
import {inflateSync} from "node:zlib";
import {createHash} from "node:crypto";
const q=JSON.parse(readFileSync(process.argv[2],"utf8"));
const mask=inflateSync(Buffer.from(q.baseline_mask_zlib_base64,"base64"));
if(createHash("sha256").update(mask).digest("hex")!==q.baseline_mask_sha256)throw Error("baseline bitmap SHA");
const actual=replayNativeFragmentClosure(q.original_coordinate_catalogue,q.results,mask);
if(JSON.stringify(actual)!==JSON.stringify(q.independent_results))throw Error("independent summary changed");
console.log(JSON.stringify({examined:actual.length,terminal:actual.filter(r=>r.terminal).map(r=>[r.d,r.t]),proved_signed_orbits:actual.reduce((s,r)=>s+r.implied.length,0),explicit_joins:actual.reduce((s,r)=>s+r.joins,0)}));
