import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';

const digest=data=>createHash('sha256').update(data).digest('hex');
const scalar=(a,b)=>a.reduce((s,x,k)=>s+x*b[k],0);
export async function derivePhysicalContact(root,seed) {
  const original=new URL('../target-24542/verify_price_checkpoint.mjs',import.meta.url);
  const source=readFileSync(original,'utf8'),stockHash=digest(source);
  assert.equal(stockHash,'d291c4f3c746aa918c4bd33254e28cbf9baaa703116d79833a5b4cd9cef6bc2b');
  const anchor='stats.terms+=terms.length;';
  assert.equal(source.split(anchor).length,2);
  const observed=source.replace(anchor,'pack.observe(V,terms,rec,B);'+anchor)
    .replace(/from\s*(['"])(\.[^'"]+)\1/g,(_,quote,path)=>'from '+JSON.stringify(new URL(path,original).href));
  const scratch=mkdtempSync(join(tmpdir(),'w113-price-contact-')),modulePath=join(scratch,'observer.mjs');
  let verify;
  try{writeFileSync(modulePath,observed);({verifyHardPricePacket:verify}=await import(pathToFileURL(modulePath).href));}
  finally{rmSync(scratch,{recursive:true,force:true});}
  const A=physicalAdj(),P=weightPoly(A,24543),contact=[];
  function observe(V,terms,rec,B) {
    const kind=rec.method||'entry';
    if(kind!=='entry'){contact.push({kind,size:V.length});return;}
    const W=terms.reduce((s,t)=>s+t.a,0n),S=V.map(v=>v.reduce((s,x)=>s+x,0));
    const gap=(i,j)=>4n*W*BigInt(S[i])*BigInt(S[j])-25n*terms.reduce((s,t)=>s+t.a*BigInt(scalar(t.Y[i],t.D[j])),0n);
    const J=V.map((_,i)=>i).filter(i=>{const d=gap(i,i);assert.ok(d>=0n);return d===0n;});
    const contacts=[];
    for(let i=0;i<J.length;i++)for(let j=0;j<i;j++){const g=gap(J[i],J[j]);assert.ok(g>=0n);if(!g)contacts.push([i,j]);}
    const vertices=J.map(k=>V[k]),nonbalanced=vertices.flatMap((v,i)=>pentagonParts(v,B.nb)?[]:[i]);
    contact.push({kind,size:V.length,vertices,nonbalanced,contacts});
  }
  const receipt=verify({mask:24543,allowPending:true,cores:[root],observe},P,seed,A);
  return {record:{j:root.index,I:root.I,contact},receipt,stockHash};
}
if(process.argv[1]===new URL(import.meta.url).pathname){
 const [path,out]=process.argv.slice(2),src=readFileSync(path),root=JSON.parse(src),original=readFileSync(new URL('price-forest.json',import.meta.url));
 const {record,receipt,stockHash}=await derivePhysicalContact(root,JSON.parse(original));
 writeFileSync(out,JSON.stringify(record)+'\n');
 console.log(JSON.stringify({root:root.index,root_sha256:digest(src),forest_sha256:digest(original),stock_sha256:stockHash,contact_sha256:digest(readFileSync(out)),receipt}));
}
