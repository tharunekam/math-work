import {readFileSync,writeFileSync} from 'node:fs';
import {resolve,dirname,join} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {rebuildNativeRows} from './native-quotient-enumeration.mjs';

export function projectSignedPrefix(catalogue, bare, initialRows, fixed, earlier) {
  const N=2187,F=3481;
  if(bare.length!==N*F || fixed.length!==2) throw Error('unexpected physical dimensions');
  const sum=new Uint16Array(N*N),minus=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++) for(let y=0;y<N;y++) sum[N*x+y]=(x+y)%3+3*sum[N*(x/3|0)+(y/3|0)];
  const add=(p,q)=>sum[p*N+q],sub=(p,q)=>add(p,minus[q]);
  for(let x=0;x<N;x++){minus[x]=add(x,x);rep[x]=Math.min(x,minus[x]);}
  const known=new Int16Array(N).fill(-1);
  function assign(d,t) {
    if(known[d]>=0 && known[d]!==t)throw Error('inconsistent fixed input');
    known[d]=known[minus[d]]=t;
  }
  assign(1,0);
  const bose=(i,p)=>3*catalogue.rows[i].reduce((z,d)=>3*z+d,0)+(catalogue.phases[i]+p)%3;
  for(const [i,j,k] of catalogue.specification) {
    const points=[bose(i,0),bose(j,0),bose(k,1)],t=points.reduce(add);
    for(const a of points)for(const b of points)if(a!==b) assign(sub(a,b),t);
  }
  const cosetMaps=[];
  for(const m of fixed){
    for(const [d,t] of m.cells)assign(d,t);
    const H=[0,...m.space,...m.space.map(s=>minus[s])],label=new Int16Array(N).fill(-1),cosets=[];
    for(let x=0;x<N;x++)if(label[x]<0){
      const affine=H.map(v=>add(x,v));for(const p of affine)label[p]=cosets.length;
      cosets.push(affine);
    }
    if(cosets.length!==81)throw Error('not a vector plane');
    cosetMaps.push({label,cosets});
  }
  const flags=new Uint8Array(bare),byFragment=Array.from({length:F},()=>[]);
  for(const [d,t,f,x,y,z] of earlier.w){
    if(f===2)continue;
    if(![d,rep[add(d,t)],rep[sub(d,t)]].includes(rep[sub(x,y)])||z!==sub(t,add(x,y)))throw Error('incorrect conditional signed witness');
    byFragment[f].push([x,1],[y,1],[z,2]);
  }
  // Opposite labels use independently established partial-plane coordinates.
  const positives=[],examples=[],hist={},cross=(type,coordinates)=>({type,coordinates});
  const hit=(t,f,coords)=>{hist[t]=(hist[t]||0)+1;if(examples.length<12)examples.push([t,f,...coords]);};
  for(let f=0;f<F;f++){
    if(f===2){positives.push([]);continue;}
    const offset=f*N,qs=[];
    for(const [p,bit] of byFragment[f]){if(flags[offset+p]&&flags[offset+p]!==bit)return {conflict:cross('inherited labels',[f,p,bit])};flags[offset+p]=bit;}
    for(let x=0;x<N;x++)if(flags[offset+x]===1)qs.push(x);
    for(let j=0;j<qs.length;j++)for(let k=0;k<j;k++){
      const x=qs[k],y=qs[j],t=known[sub(x,y)];if(t<0)continue;
      const z=sub(t,add(x,y)),old=flags[offset+z];
      if(old===2)return {conflict:cross('forced third is exterior',[f,x,y,z,t]),examples};
      if(!old){qs.push(z);flags[offset+z]=1;hit('join',f,[x,y,z,t]);if(qs.length>27)return {conflict:cross('28 required points',[f,qs]),examples};}
    }
    for(const [h,C] of cosetMaps.entries()){
      const groups=new Map;
      for(const x of qs){const i=C.label[x];if(!groups.has(i))groups.set(i,[]);groups.get(i).push(x);}
      for(const [i,line] of groups){
        if(line.length>3)return {conflict:cross('four common points in nonvector and vector planes',[f,h,line]),examples};
        if(line.length===2)throw Error('pair did not close in fixed template');
        if(line.length===3){
          const t=known[sub(line[0],line[1])];if(sub(t,add(line[0],line[1]))!==line[2])return {conflict:cross('shared triple noncollinear',[f,h,line,t]),examples};
          for(const y of C.cosets[i])if(!flags[offset+y]){flags[offset+y]=2;hit('coset',f,[h,...line,y]);}
        }
      }
    }
    positives.push(qs);
  }
  const byAxis=Array.from({length:N},()=>[]);
  for(let f=0;f<F;f++){const qs=positives[f];for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++){
    const x=qs[j],y=qs[i];byAxis[rep[sub(x,y)]].push(f*N+x,y);
  }}
  const memo=new Map,third=new Map,global=new Set([1]),equiv=[[38,85],[119,1310],[314,1260],[423,460],[870,884]];
  for(const h of fixed)for(const s of h.short)global.add(s);
  function cell(d,t){
    const key=N*d+t;if(memo.has(key))return memo.get(key);let witness=null;
    outer:for(const a of new Set([d,rep[add(d,t)],rep[sub(d,t)]])){
      const pairs=byAxis[a];
      for(let i=0;i<pairs.length;i+=2){
        const f=pairs[i]/N|0,x=pairs[i]%N,y=pairs[i+1],z=sub(t,add(x,y));
        if(flags[f*N+z]===2){witness=[f,x,y,z];break outer;}
      }
    }
    memo.set(key,witness);if(witness)third.set(key,witness);return witness;
  }
  const allowed29=new Set(earlier.eligible29),domains=[],reasons={};
  for(const [s,rs]of initialRows){
    if(fixed.some(h=>h.support===s))continue;
    const good=[];
    for(const m of rs){
      let why=null;
      if(s===29&&!allowed29.has(m.id))why='earlier signed spectrum on 29';
      if(!why)for(const h of fixed){
        const shared=h.space.filter(d=>m.space.includes(d));if(shared.length>1||shared.some(d=>!m.short.includes(d)||!h.short.includes(d))){why='intersecting vector spaces';break;}
      }
      if(!why){
        const S=new Set([...global,...m.short]);for(const [a,b]of equiv)if(S.has(a)||S.has(b)){S.add(a);S.add(b);}
        if([...S].some(x=>known[x]>0 || m.cells.some(([d,t])=>x===d&&t>0)))why='required short versus fixed nonshort';
        if(!why)for(const a of S){for(const b of S)if(a<b&&(S.has(rep[add(a,b)])||S.has(rep[sub(a,b)]))){why='three collinear short directions';break;}if(why)break;}
      }
      if(!why)for(const [d,t]of m.cells)if(cell(d,t)){why='conditional true pair and exterior third';break;}
      if(why)reasons[why]=(reasons[why]||0)+1;
      else good.push(m.id);
    }
    domains.push([s,good]);
  }
  return {domains,classification:reasons,physical_deductions:hist,conditional_signed_cell_witnesses:[...third].map(([k,w])=>[k/N|0,k%N,...w]),operation_examples:examples};
}
export function makeReceipt(earlier, result, modelCount, digest) {
  const base={specimen:323,condition:[[27,10],[19,earlier.id]],domain36_source:'968fc79ba452813f50590cb86290a191fa4653d6',previous_conditional_root:'b8d107ce6803059f5ecc2e74033d04e2c8c03b43',signed_options_before_this_filter:modelCount};
  if(result.conflict) return {...base, conflict:result.conflict, operation_examples:result.examples||[]};
  const domains=result.domains.map(([s,ids])=>{
    const bytes=new Uint8Array(Math.ceil(Math.max(0,...ids)/8));
    for(const i of ids) bytes[(i-1)>>3]|=1<<((i-1)&7);
    return [s,ids.length,bytes.toBase64()];
  });
  const witnesses=result.conditional_signed_cell_witnesses;
  const ordered=JSON.stringify(witnesses);
  const encoded=Uint8Array.from(ordered,c=>c.charCodeAt(0));
  return {...base,compulsory_signed_domains:domains,observed_exterior_third_witnesses:witnesses.length,ordered_physical_witnesses_sha256:digest(encoded),sample_physical_witnesses:witnesses.slice(0,12),operation_examples:result.operation_examples,reservations:'Excludes the 15 earlier complete conditional domain files, and eight independently rejected signed roots. Only the 76 assigned prefixes are considered.',physical_deductions:result.physical_deductions,classification:result.classification,empty_supports:domains.filter(x=>!x[1]).map(x=>x[0])};
}
if(process.argv[1] && pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
 const [argId,output]=process.argv.slice(2);if(!output)throw Error('node project-residual-native-prefix.mjs SIGNED_ID receipt.json');
 const id=Number(argId), dir=dirname(fileURLToPath(import.meta.url)), json=p=>JSON.parse(readFileSync(p,'utf8')), data=f=>json(join(dir,f));
 const sha=x=>createHash('sha256').update(x).digest('hex'),input=data('native-short-equivalences-and-1996.json'),all36=data('native-36-original-survivor-bitmaps.json');
 const partition=data('native-27-10-signed-215-partition.json'),reservation=data('native-76-secondary-reservation.json');
 if(!reservation.signed_ids.includes(id))throw Error('outside the 76 distinct signed second hosts');
 const root=data('three-conditional-native-domains.json').prefixes[0],ls=root.allowed_by_support.map(([support,count,encoded])=>Buffer.from(encoded,'base64'));
 const rows=Array.from({length:36},()=>[]),frozen=new Map();
 const rebuilt=rebuildNativeRows(input.coordinate_catalogue,all36.supports,Array.from({length:36},()=>new Set),m=>{
   if(ls[m.support][(m.id-1)>>3] & (1<<((m.id-1)&7))){rows[m.support].push(m);frozen.set(m.support+':'+m.id,m);}
 });
 if(sha(rebuilt.output)!==all36.possible_signed_sha256)throw Error('unconditioned native table changed');
 const shortDomain=resolve(dir,'../../..','short-domain'),bare=new Uint8Array(3481*2187);
 for(const i of [0,1150,2300,3450]){const s=json(join(shortDomain,'bare-physical-flags-'+i+'.json'));bare.set(inflateSync(Buffer.from(s.flags_zlib_base64,'base64')),i*2187);}
 if(sha(bare)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('incorrect bare physical input');
 const allowed=new Map(partition.remaining_with_allowed_support29_rows);
 let earlier;for(const [[lo,hi]] of partition.twenty_range_sources){
   const q=data('native-27-10-deep-19-'+String(lo).padStart(3,'0')+'-'+String(hi).padStart(3,'0')+'.json').records.find(x=>x.support19===id);
   if(q){earlier={id,model:q.model,eligible29:allowed.get(id),w:(q.leaf.all_29_direct_witnesses||[]).filter(x=>x[1][0]==='forbidden_signed_cell').map(x=>x[1].slice(1))};break;}
 }
 if(!earlier)throw Error('missing historical root');
 const state=rows.map((rs,i)=>[i,rs]),raw=projectSignedPrefix(input.coordinate_catalogue,bare,state,[frozen.get('27:10'),earlier.model],earlier);
 const result=makeReceipt(earlier,raw,rows.reduce((n,rs,i)=>n+([19,27].includes(i)?0:rs.length),0),sha);
 writeFileSync(output,JSON.stringify(result)+'\n');
}
