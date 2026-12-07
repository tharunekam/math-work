import {readFileSync} from "node:fs";

function compileSixRow(m,n,word,mask,label) {
 const times=label.match(/^(.*)\*(~?)(\d+)$/);
 if(times){
  const base=times[1];
  if(!/^(?:x[+-]\d+|mass[01]|excess[01]|out(?:Up)?\d+|pred\d+|predT\d+:\d+:\d+|pair\d+:\d+:[01]|order\d+:\d+)$/.test(base))throw new Error("Invalid RLT label "+base);
  const evaluate=compileSixRow(m,n,word,mask,base),i=+times[3],complement=times[2]==="~";
  if(i>=2*(m+n))throw new Error("Bad coordinate index");
  return x=>evaluate(x)*(complement?1-x[i]:x[i]);
 }
 const K=m+n,vertices=Array.from({length:K},(_,i)=>i);
 const matrix=Array.from({length:K},()=>Array(K).fill(0)),left=vertices.slice(0,m),right=vertices.slice(m);
 for(const i of left)for(const j of right){if((word>>(n*i+j-m))&1)matrix[i][j]=1;else matrix[j][i]=1;}
 const paths=new Set();
 for(const i of vertices)for(const j of vertices)if(matrix[i][j])for(const h of vertices)if(matrix[j][h])paths.add([i,j,h].sort((a,b)=>a-b).join(""));
 const activeFaces=[...paths].sort().filter((s,i)=>mask&(1<<i)).map(s=>[...s].map(Number));
 const pred=vertices.map(i=>vertices.filter(j=>matrix[j][i])),dest=vertices.map(i=>vertices.filter(j=>matrix[i][j]));
 const parts=[left,right],side=i=>+(i>=m);
 const members=(i,j)=>activeFaces.filter(f=>f.includes(i)&&f.includes(j)).map(f=>f.find(v=>v!==i&&v!==j));
 const children=Number(label.match(/\d+/)?.[0]);
 if(label.startsWith("x+"))return x=>x[children];
 if(label.startsWith("x-"))return x=>1-x[children];
 if(label.startsWith("tan")){const [i,a]=label.slice(3).split(":").map(Number);return x=>(4*x[i]-a)**2;}
 if(label.startsWith("ds")){const [i,j]=label.slice(2).split(":").map(Number);return x=>(x[i]-x[j])**2;}
 return x=>{
  const p=x.slice(0,K),r=x.slice(K),sum=(a,f)=>a.reduce((s,v,j)=>s+f(v,j),0);
  const h=parts.map(vs=>sum(vs,i=>p[i])),z=parts.map(vs=>sum(vs,i=>p[i]*r[i])),Z=z[0]+z[1],delta=1-2*Z;
  const cap=parts.map((vs,si)=>parts[1-si].length-sum(parts[1-si],i=>r[i])-sum(vs,i=>(pred[i].length-1)*p[i]));
  const out=dest.map(vs=>sum(vs,i=>p[i])),inc=pred.map(vs=>sum(vs,i=>p[i]*r[i])),U=r.map(v=>1-v);
  const marg=(i)=>sum(activeFaces.filter(f=>f.includes(i)),f=>f.filter(j=>j!==i).reduce((prod,j)=>prod*p[j],1));
  if(label==="moment")return Z-1+(cap[0]-1)*(cap[1]-1);
  if(label==="gap")return delta;
  const short=label.match(/^(mass|excess|sideH|sideC|out|outUp|station|delSq|delIn)(\d+)$/);
  if(short){const i=+short[2];switch(short[1]){
   case "mass":return cap[i]-1;case "excess":return cap[i]-h[i];
   case "sideH":return 3*h[i]-2*Z;case "sideC":return 2*z[i]-z[1-i];
   case "out":return U[i]-out[i];case "outUp":return cap[1-side(i)]-h[1-side(i)]-U[i]+out[i];
   case "station":return 6*inc[i]-3*r[i]**2-8*marg(i);
   case "delSq":return 3*(parts[side(i)].length-1)*p[i]**2-delta;
   case "delIn":return 3*p[i]*(cap[1-side(i)]-1+r[i])-delta;
  }}
  if(/^S[01]:/.test(label)){const [s,ds,ls]=label.split(":"),si=+s.slice(1),den=+ds,ns=ls.split(",").map(Number);
   if(ns.length!==parts[si].length)throw new Error("Bad side assignment");
   return den**2*(4*z[si]-2*z[1-si])+sum(parts[si],(v,j)=>-6*den*ns[j]*p[v]*r[v]+3*ns[j]**2*p[v]);
  }
  const pr=label.match(/^(predT|predCap|pred1|pred)(\d+)(?::(\d+))?(?::(\d+))?$/);
  if(pr){const i=+pr[2];if(pred[i].length!==1)throw new Error("Invalid unique predecessor");
   const j=pred[i][0],slack=6*r[j]-8*sum(members(i,j),v=>p[v]);
   if(pr[1]==="pred")return slack;
   if(pr[1]==="predT"){const a=+pr[3],b=+pr[4];return b*b*slack+3*a*a*p[j]-6*a*b*r[i];}
   const far=sum(activeFaces.filter(f=>f.includes(i)&&!f.includes(j)),f=>f.filter(v=>v!==i).reduce((v,t)=>v*p[t],1));
   const rem=3*r[i]**2+8*far;
   if(pr[1]==="pred1")return slack-rem;
   const hi=+pr[3];if(!matrix[hi][j])throw new Error("Invalid predecessor mass cap");
   return (U[hi]-out[hi]+p[j])*slack-rem;
  }
  const pn=label.match(/^(pair|twinS|twinI|twinP|twinSum|twinDiff)(\d+):(\d+)(?::([01]))?$/);
  if(pn){
   const i=+pn[2],j=+pn[3];if(i===j||side(i)!==side(j))throw new Error("Invalid same-side pair");
   const co=sum(vertices.filter(v=>matrix[i][v]&&matrix[j][v]),v=>p[v]);
   if(pn[1]==="pair"){
    const commonIn=sum(vertices.filter(v=>matrix[v][i]&&matrix[v][j]),v=>p[v]);
    const lower=pn[4]==="0"?co:U[i]+U[j]-cap[1-side(i)]+commonIn;
    return 3*(U[i]-lower+out[j]-co)-8*sum(members(i,j),v=>p[v]);
   }
   if(dest[i].join(",")!==dest[j].join(","))throw new Error("Non-twin label");
   if(pn[1]==="twinS")return 3*p[i]**2-delta;
   if(pn[1]==="twinI")return 3*p[i]*(U[j]-co)-delta;
   if(pn[1]==="twinP")return 3*p[i]*p[j]-delta;
   if(pn[1]==="twinSum")return 6*(p[i]+p[j])**2-8*delta;
   if(!pred[i].some(v=>pred[j].includes(v)))throw new Error("Twin sum weights lack unit cap");
   return 3*(p[i]+p[j])*(U[i]+U[j]-2*co)-8*delta;
  }
  throw new Error("Unknown six-active row "+label);
 };
}

function interpolateQuadratic(evaluate) {
  const origin=Array(12).fill(0),constant=evaluate(origin);
  const unitValues=[],twiceValues=[],linear=[],squares=[];
  for(let i=0;i<12;i++){
    const unit=origin.slice();unit[i]=1;const atOne=evaluate(unit);
    const twice=origin.slice();twice[i]=2;const atTwo=evaluate(twice);
    const square=(atTwo-2*atOne+constant)/2;
    unitValues.push(atOne);twiceValues.push(atTwo);squares.push(square);
    linear.push(atOne-constant-square);
  }
  const coefficients=[...linear];
  for(let i=0;i<12;i++)for(let j=i;j<12;j++){
    if(i===j){coefficients.push(squares[i]);continue;}
    const point=origin.slice();point[i]=1;point[j]=1;
    coefficients.push(evaluate(point)-unitValues[i]-unitValues[j]+constant);
  }
  if(!Number.isSafeInteger(constant)||coefficients.some(value=>!Number.isSafeInteger(value)))throw new Error("Noninteger row reconstruction");
  return {bound:constant,row:coefficients.map(value=>-value)};
}

function activeFaceAutomorphisms(model){
 const {m,n,word,faces}=model,K=m+n,verts=Array.from({length:K},(_,i)=>i),perms=k=>{let p=[[]];for(let j=0;j<k;j++)p=p.flatMap(v=>Array.from({length:j+1},(_,i)=>[...v.slice(0,i),j,...v.slice(i)]));return p;};
 const bit=(i,j)=>!!(word&(1<<(n*i+j-m))),arc=(i,j)=>i<m&&j>=m?bit(i,j):i>=m&&j<m?!bit(j,i):false;
 const faceIndex=new Map(faces.map((f,i)=>[f.join(","),i])),maps=[];
 for(const a of perms(m))for(const b of perms(n))for(const flip of (m===n?[0,1]:[0])){
  const p=verts.map(v=>v<m?a[v]+(flip?m:0):b[v-m]+(flip?0:m));
  if(verts.some(i=>verts.some(j=>arc(i,j)!==arc(p[i],p[j]))))continue;
  maps.push(faces.map(f=>faceIndex.get(f.map(i=>p[i]).sort((u,v)=>u-v).join(","))));
 }
 return maps;
}
function certifySixSubsets(geometry,certs) {
 const groups=[],allResults=[];
 for(const model of geometry){
  const docs=certs.filter(c=>c.m===model.m&&c.word===model.word);
  const size=2**model.faces.length,autos=activeFaceAutomorphisms(model),inferred=new Set(),active=Array.from({length:size},(_,m)=>model.squares.every(q=>!!(q&m))),covered=new Set();
  const diagnostics=[];
  for(const doc of docs){
   function combination(mask){
    const vec=Array(91).fill(0n);
    for(const entry of doc.weights){
     const big=BigInt(entry.multiplier);if(big<=0n)throw new Error("Nonpositive coefficient");
     const rr=interpolateQuadratic(compileSixRow(model.m,model.n,model.word,mask,entry.label));
     vec[0]+=big*BigInt(rr.bound);
     for(let i=0;i<90;i++)vec[i+1]+=big*BigInt(rr.row[i]);
    }
    return vec;
   }
   const base=combination(0),deltas=model.faces.map((_,j)=>combination(1<<j).map((v,h)=>v-base[h]));
   const initial=combination(doc.mask),combined=base.slice();
   for(let j=0;j<deltas.length;j++)if(doc.mask&(1<<j))for(let h=0;h<91;h++)combined[h]+=deltas[j][h];
   if(initial.some((v,h)=>v!==combined[h]))throw new Error("Non-affine certificate row");
   const gap=vector=>vector.slice(1).reduce((s,a)=>s+(a<0n?a:0n),-vector[0]);
   if(gap(combined)<=0n||String(gap(combined))!==doc.gap)throw new Error("Original mask certificate failed");
   const current=base.slice();let last=0,won=0,minGap=null;
   for(let step=0;step<size;step++){
    const gray=step^(step>>1);
    if(step){const change=gray^last,j=31-Math.clz32(change),sgn=(gray&change)?1n:-1n;
      for(let h=0;h<91;h++)current[h]+=sgn*deltas[j][h];}
    {const g=gap(current);if(g>0n){inferred.add(gray);if(active[gray]){covered.add(gray);won++;}if(minGap===null||g<minGap)minGap=g;}}
    last=gray;
   }
   diagnostics.push({discovery_mask:doc.mask,selected_rows:doc.weights.length,original_gap:doc.gap,exact_coverage:won,minimum_positive_gap:minGap===null?null:String(minGap)});
  }
  const hull=Array(size).fill(false);for(const h of inferred)for(const p of autos){let mask=0;for(let i=0;i<p.length;i++)if(h&(1<<i))mask|=1<<p[i];hull[mask]=true;}for(let i=0;i<model.faces.length;i++)for(let h=0;h<size;h++)if(h&(1<<i))hull[h]||=hull[h^(1<<i)];const direct=covered.size;for(let h=0;h<size;h++)if(hull[h]&&active[h])covered.add(h);const remaining=[];for(let m=0;m<size;m++)if(active[m]&&!covered.has(m))remaining.push(m);
  groups.push({sides:[model.m,model.n],word:model.word,total:model.families,seed_certificates:docs.length,automorphisms:autos.length,direct_signed_boxes:direct,proved:covered.size,remaining:remaining.length,certificates:diagnostics});
  allResults.push({word:model.word,m:model.m,remaining});
 }
 return {status:"SIX_ACTIVE_EXACT_AFFINE_SIGNED_BOXES",summary:{total:groups.reduce((a,v)=>a+v.total,0),proved:groups.reduce((a,v)=>a+v.proved,0),remaining:groups.reduce((a,v)=>a+v.remaining,0),seed_certificates:certs.length},groups,remaining:allResults};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const result=certifySixSubsets(read("./six-active-catalogue.json"),read("./six-affine-seed-certs.json"));
if(result.summary.proved!==1026||result.summary.total!==17076)throw new Error("Unexpected mask census");
console.log(JSON.stringify(result));
