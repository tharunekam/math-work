import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {rebuildNativeRows} from '../../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';

const parent=new URL('../',import.meta.url);
const read=p=>JSON.parse(readFileSync(new URL(p,parent)));
const digest=b=>createHash('sha256').update(b).digest('hex');
const decode=s=>Buffer.from(s,'base64');
function snapshot(name) {
  const r=read('./snapshot-1468653-'+name+'.json'),code=decode(r.packed_base64),raw=new Uint8Array(r.raw_bytes);
  assert.equal(digest(code),r.packed_sha256);let j=0,k=0;
  while(j<code.length){const first=code[j++],length=(first&127)+1;
    assert(k+length<=raw.length);
    if(first&128){assert(j<code.length);raw.fill(code[j++],k,k+length);}
    else{assert(j+length<=code.length);raw.set(code.subarray(j,j+length),k);j+=length;}
    k+=length;
  }
  assert.equal(k,raw.length);assert.equal(digest(raw),r.sha256);return raw;
}
function physical(k) {
  const flags=new Uint8Array(3481*2187),source=read('../../primary-'+k+'-physical-delta.json'),later=read('./primary-'+k+'-physical.json').result;
  for(const start of[0,1150,2300,3450]){const row=read('../../../bare-physical-flags-'+start+'.json'),raw=inflateSync(decode(row.flags_zlib_base64));
    assert.equal(digest(raw),row.sha256);flags.set(raw,2187*start);}
  assert.equal(digest(flags),source.bare_shard_aggregate_sha256);
  for(const id of read('../../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json').new_exterior_indices){assert.notEqual(flags[id],1);flags[id]=2;}
  function extend(encoded,paired) {
    let previous=-1,place=1,code=0;
    for(const b of decode(encoded)){code+=(b&127)*place;if(b&128){place*=128;continue;}
      previous+=1+(paired?Math.floor(code/2):code);assert(previous<flags.length&&flags[previous]===0);
      flags[previous]=paired?1+code%2:2;place=1;code=0;}
    assert.equal(place,1);
  }
  extend(source.delta_base64,true);assert.equal(digest(flags),source.flags_sha256);
  extend(later.ordered_new_exteriors_base64,false);assert.equal(digest(flags),later.full_flags_sha256);
  return flags;
}
export function compactPrimary(k) {
  assert([1660,1664].includes(k));const j=k===1660?0:1,N=2187,plus=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)plus[N*x+y]=(x%3+y%3)%3+3*plus[N*Math.floor(x/3)+Math.floor(y/3)];
  const add=(x,y)=>plus[N*x+y],sub=(x,y)=>plus[N*x+opp[y]];
  for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
  const spec=read('../../fixed-host-quotient.json'),cat=spec.catalogue,D=new Int16Array(N).fill(-1);
  D[1]=D[2]=0;const marks=[];
  for(const tri of cat.specification){
    const pts=tri.map((row,i)=>3*cat.rows[row].reduce((n,a)=>n*3+a,0)+(cat.phases[row]+Number(i===2))%3),total=add(pts[0],add(pts[1],pts[2]));
    const mark=new Set([rep[total]]);for(const x of pts)for(const y of pts)if(x!==y){const d=sub(x,y);D[d]=total;mark.add(rep[d]);}
    assert.equal(mark.size,4);marks.push([...mark]);
  }
  const g={N,F:3481,D,rep,opp,add,sub};
  const original=read('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json').supports;
  const global=read('../../../../template-bank/joint-independent/global-cap/native-36-after-short-256.json');
  const model=read('../native-propagation/signed-domain.json').models[j],prefix=read('./signed-projection.json').models[j];
  const allowed=new Set(read('./remaining-after-153.json').primary_models[j].unclassified.map(x=>x[1]));
  const removed=Array.from({length:36},()=>new Set());
  for(const [s,id]of [...prefix.earlier_removed,...prefix.removed,...(j?[[19,672]]:[[19,1301],[19,672]])])removed[s].add(id);
  const globalRows=global.signed_domains.map(([s,n,b],i)=>{assert.equal(s,i);return decode(b);});
  if(typeof Uint8Array.fromBase64!=='function')Uint8Array.fromBase64=s=>Uint8Array.from(decode(s));
  const bank=[],seen=Array.from({length:36},()=>new Set());
  rebuildNativeRows(cat,original.map((r,i)=>({...r,survivor_bitmap:model.updated_domains[i][2]})),removed,row=>{
    const i=row.id-1;if(!(globalRows[row.support][i>>>3]&(1<<(i&7)))||(row.support===19&&!allowed.has(row.id)))return;
    bank.push({support:row.support,id:row.id,cells:row.cells});
    for(const [d,t] of row.cells)seen[row.support].add(d*N+t);
  });
  const expected=read('./all-marks-after-153.json').models[j];assert.equal(bank.length,expected.total_native_rows);
  const common=snapshot('common'),side=snapshot('primary-'+k+'-xor'),mask=Uint8Array.from(common,(b,i)=>b|side[i]);
  const set=(d,t)=>{const i=d*N+t;mask[i>>>3]|=1<<(i&7);};
  for(const d of[112,1105,1208])set(d,1959);
  assert.equal(digest(mask),j?'6062af743236346bf94d0aefa725d25e42c48f4bfa40823053d4aa4aab2103d8':'c607642e16a8f25526a2da46a95923c2a071279f54fba2418c6320c06838a22a');
  const extra=inflateSync(decode(global.absolute_increment_zlib_base64));assert.equal(digest(extra),global.absolute_increment_sha256);
  for(let i=0;i<mask.length;i++)mask[i]|=extra[i];
  // For each compulsory native support, visit its meeting projective lines
  // directly. Repeated lines have the same idempotent signed implications.
  for(let s=0;s<marks.length;s++)for(const u of marks[s])for(let v=1;v<N;v++){
    if(rep[v]!==v||u===v)continue;const dirs=[u,v,rep[add(u,v)],rep[sub(u,v)]];
    for(const h of dirs){const axes=dirs.filter(d=>d!==h);
      for(const t of[h,opp[h]])if(!seen[s].has(axes[0]*N+t))for(const d of axes)set(d,t);
    }
  }
  assert.equal(digest(mask),expected.sha256);
  return {g,bank,mask,flags:physical(k),primary:spec.primary_tables[j]};
}
