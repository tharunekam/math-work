import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync,deflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
export function coordinates(){
 const n=2187,add=new Int16Array(n*n),neg=new Int16Array(n),rep=new Int16Array(n);
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)add[x*n+y]=(x+y)%3+3*add[Math.floor(x/3)*n+Math.floor(y/3)];
 const plus=(x,y)=>add[x*n+y];for(let x=0;x<n;x++){neg[x]=plus(x,x);rep[x]=Math.min(x,neg[x]);}
 const minus=(x,y)=>plus(x,neg[y]),axis=(x,y)=>rep[minus(x,y)];
 return {plus,minus,axis,rep,neg};
}
export function originalSigns(catalogue,A){
 const {plus,axis}=A,values=new Map([[1,0]]);
 const enc=v=>v.reduce((a,b)=>3*a+b,0);
 for(const [i,j,k] of catalogue.specification){
   const p=[[i,0],[j,0],[k,1]].map(([r,e])=>enc([...catalogue.rows[r],(catalogue.phases[r]+e)%3]));
   const t=plus(p[0],plus(p[1],p[2]));
   for(let i=1;i<3;i++)for(let j=0;j<i;j++)values.set(axis(p[i],p[j]),t);
 }
 return values;
}
const study='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const rootdir=study+'/nonvector-plane-1/conditional-39/native-host-check/marked-635162';
const read=path=>JSON.parse(readFileSync(path));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function evaluate() {
 const A=coordinates(), {plus,minus,axis,rep,neg}=A;
 const dossier=read(rootdir+'/eight-bare-exterior-consequences.json'),base=read(rootdir+'/point-39-exterior.json');
 if(base.conclusion!=='EXTERIOR'||base.point!==39||base.plane!==1)throw Error('Root result missing');
 const bare=read(study+'/nonvector-plane-1/verified-outside-after-18.json').required;
 const catalogue=read(study+'/nonvector-plane-1/conditional-39/signed-input-39.json').catalogue;
 const signs=originalSigns(catalogue,A);
 const raw=inflateSync(Buffer.from(read(study+'/short-domain/nonvector-fragments.json').data,'base64'));
 if(hash(raw)!=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad')throw Error('Wrong mandatory fragment bank');
 const Fs=JSON.parse(raw);
 const actual=Fs[2][1].map(x=>plus(x,1541)).sort((a,b)=>a-b);
 if(JSON.stringify(actual)!==JSON.stringify(bare)||signs.size!==109)throw Error('Wrong physical coordinates or initial table');
 const flags=read(study+'/short-domain/bare-physical-flags-0.json');
 const bareFlags=inflateSync(Buffer.from(flags.flags_zlib_base64,'base64'));
 if(hash(bareFlags)!=='5d31b4e3262afd5ac9c64caa6db49bc1490f6071c1839e10da1f5a8b74770701')throw Error('Wrong initial incidence flags');
 for(const q of dossier.proofs){
  const known=new Set([...bare,q.point]);
  if(q.type==='bare-joins'){
   for(const [a,b,d,t,c] of q.joins){
    if(!known.has(a)||!known.has(b)||axis(a,b)!==d||signs.get(d)!==t||minus(t,plus(a,b))!==c)throw Error('Invalid physical join');
    known.add(c);
   }
  }else if(q.type==='noncollinear-glue'){
   const translated=Fs[q.fragment][1].map(x=>plus(x,q.shift)),[a,b]=q.noncollinear_pair;
   if(!q.shared.every(x=>known.has(x)&&translated.includes(x))||!q.shared.includes(a)||!q.shared.includes(b)||
     axis(a,b)!==q.direction||signs.get(q.direction)!==q.actual_sum||q.shared.reduce(plus)!==q.proposed_collinear_sum||
     q.actual_sum===q.proposed_collinear_sum)throw Error('Invalid translated noncollinearity');
   for(const x of translated)known.add(x);
  }else throw Error('Unexpected rule');
  if(!known.has(39)||minus(q.point,1541)!==q.canonical_fragment_2_offset||
   bareFlags[2*2187+q.canonical_fragment_2_offset]!==0)throw Error('Incomplete implication or previously classified point');
 }
 const src=read(study+'/global-vector-hosts/absolute-signed-635162.json');
 const old=inflateSync(Buffer.from(src.bitmask_zlib_base64,'base64')),b=Buffer.from(old),delta=Buffer.alloc(b.length);
 if(hash(old)!=='9ffb917eb0bcf1aff0ee780e3f70d4eb902c348fd32c468a21c00a896f6af4ad')throw Error('Wrong absolute mask');
 const F=Fs[2][1],rows=new Map();
 let considered=0,alreadyFixed=0;
 for(let i=1;i<F.length;i++)for(let j=0;j<i;j++)for(const q of dossier.proofs){
   considered++;
   const x=F[i],y=F[j],g=q.canonical_fragment_2_offset,d=axis(x,y),t=plus(g,plus(x,y));
   const axes=[...new Set([d,rep[plus(d,t)],rep[minus(d,t)]])].sort((a,b)=>a-b);
   if(axes.some(a=>signs.has(a)&&signs.get(a)!==t)||t&&signs.get(rep[t])===0){alreadyFixed++;continue;}
   rows.set(axes.join()+','+t,{axes,t,witness:[x,y,g,d,t]});
 }
 const newOrbits=[];let existing=0,cells=0;
 for(const r of rows.values()){
  const added=[];
  for(const a of r.axes){const k=2187*a+r.t,flag=1<<(k&7);
   if(old[k>>3]&flag){existing++;continue;}
   if(b[k>>3]&flag)throw Error('Unexpected duplicated new cell');
   b[k>>3]|=flag;delta[k>>3]|=flag;added.push(a);cells++;
  }
  if(added.length)newOrbits.push({...r,new_axes:added});
 }
 const count=b.reduce((n,v)=>{for(;v;v&=v-1)n++;return n},0);
 return {receipt:{rooted_sample:323,required_pair_directions:36,verified_new_fragment_2_exteriors:dossier.proofs.map(x=>x.canonical_fragment_2_offset),
 individual_negative_pair_tests:considered,trivially_incompatible_native_choices:alreadyFixed,distinct_eligible_long_orbits:rows.size,already_in_parent_cells:existing,
 new_long_orbits:newOrbits.length,new_signed_cells:cells,new_orbits:newOrbits,parent_signed_cells:635162,absolute_signed_cells:count,
 parent_sha256:hash(old),delta_sha256:hash(delta),absolute_sha256:hash(b),ambient_solution:false},mask:b};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [path,mask]=process.argv.slice(2);if(!path)throw Error('Expected RECEIPT.json [MASK.zlib]');
 const out=evaluate();writeFileSync(path,JSON.stringify(out.receipt,null,2)+'\n');
 if(mask)writeFileSync(mask,deflateSync(out.mask,{level:9}));
}
