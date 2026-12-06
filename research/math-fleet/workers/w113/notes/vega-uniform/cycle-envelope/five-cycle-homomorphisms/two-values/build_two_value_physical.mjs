import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join,resolve} from 'node:path';
import {createHash} from 'node:crypto';

const sha256=s=>createHash('sha256').update(s).digest('hex');

function buildPhysical(rows, templates, isos, reps, sink) {
  const check=(b,m)=>{if(!b)throw new Error(m);};
  const vs=Array.from({length:13},(_,i)=>i);
  const masks=new Map();
  function vertices(m){if(!masks.has(m))masks.set(m,vs.filter(i=>m&(1<<i)));return masks.get(m);}
  function move(m,f){let n=0;for(const i of vertices(m)) {check(f[i]>=0,'Isomorphism image undefined');n|=1<<f[i];}return n;}
  const representative=new Map(reps.map(([m,a,ss])=>[m+'/'+a,ss]));
  const stats={original_lines:0,original_intervals:0,coordinate_inequalities:0,ordered_mixed_products:0,interior_endpoint_controls:0,reversed_lines:0,modules:0,greatest_units:0,representatives_used:0};
  const used=new Set();
  const moduleSize=128;
  const generated=[];
  const quoted=k=>'⟨'+k.join(',')+'⟩';
  let proofs=[];
  function emit(){
    if(!proofs.length)return;
    const name='TwoValuePhysical'+String(stats.modules).padStart(3,'0');
    const code=['import TwoValueIntervalCore','','namespace VegaTwoValues.Physical','open VegaTwoValues','set_option maxRecDepth 32000','set_option maxHeartbeats 0','',...proofs,'end VegaTwoValues.Physical',''].join('\n');
    generated.push(sink(name+'.lean',code));stats.modules++;proofs=[];
  }
  function knot(m,a,n,d,F,p){
    const b=m^a,L=vertices(a).length,R=vertices(b).length,u=2*d*L*R;
    check(0<=n&&n<=d&&d>0&&L&&R&&!(F&~m)&&(p===13||(vertices(m).includes(p)&&!(F&(1<<p)))),'Ill-formed knot');
    const c=vs.map(i=>(a&(1<<i))?2*(d-n)*R:(b&(1<<i))?2*n*L:0);
    const x=c.map((z,i)=>(F&(1<<i))?z:0);
    if(p!==13)x[p]=u/2-x.reduce((s,z)=>s+z,0);
    check(2*x.reduce((s,z)=>s+z,0)===u&&c.reduce((s,z)=>s+z,0)===u&&x.every((z,i)=>Number.isSafeInteger(z)&&z>=0&&z<=c[i]),'Actual physical box or half mass');
    stats.coordinate_inequalities+=13;stats.greatest_units=Math.max(stats.greatest_units,u);
    return {u,x,degree:rows.map(z=>vertices(z).reduce((s,i)=>s+x[i],0))};
  }
  function control(v,w){
    const form=v.degree.reduce((s,z,i)=>s+z*w.x[i],0),sq=v.u*w.u;
    check(Number.isSafeInteger(176*form)&&Number.isSafeInteger(7*sq)&&25*form<=sq,'Physical mixed 1/50 test');
    stats.ordered_mixed_products++;return 176*form<=7*sq;
  }
  for(const m of templates.maps.map(a=>a.support).sort((a,b)=>a-b)){
    check(isos.images[m] && Array.isArray(isos.images[m].f),'Missing original support map');
    const {r,f}=isos.images[m], group=isos.groups[r];
    for(let a=1;a<m;a++){
      if((a&m)!==a||a>=(m^a))continue;
      let hit=null;
      const A=move(a,f);
      for(const g of group){
        const q=move(A,g);
        for(const reversed of [false,true]){
          const k=r+'/'+(reversed?(r^q):q);
          if(representative.has(k)){hit={key:k,g,reversed};break;}
        }
        if(hit)break;
      }
      check(hit,'Uncovered partition '+m+'/'+a);
      used.add(hit.key);
      const inv=Array(13).fill(-1);
      for(const i of vertices(m)){const j=hit.g[f[i]];check(inv[j]===-1,'Repeated image');inv[j]=i;}
      check(move(r,inv)===m,'Inverse mismatch');
      const base=representative.get(hit.key);
      const ss=hit.reversed?base.slice().reverse():base;
      if(hit.reversed)stats.reversed_lines++;
      const leaf=[];
      let last=[0,1];
      for(let [l,L,u,U,F,p,G,q] of ss){
        F=move(F,inv);G=move(G,inv);p=p<0?13:inv[p];q=q<0?13:inv[q];
        if(hit.reversed){[l,L,u,U,F,p,G,q]=[U-u,U,L-l,L,G,q,F,p];}
        check(l===last[0]&&L===last[1]&&l*U<u*L,'Unclosed or unordered physical chain');
        const x=knot(m,a,l,L,F,p),y=knot(m,a,u,U,G,q);
        const left=control(x,x),mixed=control(x,y),right=control(y,y);
        check((l===0||left)&&(u===U||right)&&(left||mixed||right),'Physical strengthened gap');
        stats.interior_endpoint_controls+=Number(l>0)+Number(u<U);
        last=[u,U];stats.original_intervals++;
        leaf.push('(Chain.segment '+quoted([l,L,F,p])+' '+quoted([u,U,G,q])+' (by decide +kernel))');
      }
      check(last[0]===1&&last[1]===1,'Final physical denominator');
      const proof=leaf.reduceRight((res,s)=>res?'(Chain.glue '+s+' '+res+')':s,'');
      proofs.push('theorem line_'+m+'_'+a+' : Chain '+quoted([a,m^a])+' 0 1 1 1 :=\n  '+proof+'\n');
      stats.original_lines++;if(proofs.length===moduleSize)emit();
    }
  }
  emit();stats.representatives_used=used.size;
  check(used.size===8168&&stats.original_lines===98952,'Incomplete original census');
  return {module_size:moduleSize,statistics:stats,files:generated};
}

function main() {
  const base=new URL('../',import.meta.url);
  const names=['../../../c00-sharpness/C00PrimitiveGuard.lean','six-positive-templates.json',
    'two-value-isomorphisms.json','two-value-segments.json'];
  const pins=['680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b',
    'aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d',
    '694c5de7be84b365c285e5d33d73c24c3c7f437d90570f448b6a5873622b06a5',
    '7a2922d22d8f82368bb790c358e424967bf6a6458c03f702c76e5f3a2f7c7fc3'];
  const data=names.map((name,i)=>{
    const s=readFileSync(new URL(name,base),'utf8');
    if(sha256(s)!==pins[i])throw new Error('Original input digest '+name);
    return s;
  });
  const raw=data[0].match(/def rowMask[\s\S]*?\| _ => 0/)[0];
  const rows=[...raw.matchAll(/\| \d+ => (\d+)/g)].map(x=>Number(x[1]));
  if(rows.length!==13)throw new Error('Source graph order');
  const args=process.argv.slice(2);
  if(args.length!==0 && (args.length!==2||args[0]!=='--output'))
    throw new Error('Usage: node build_two_value_physical.mjs [--output DIRECTORY]');
  const dest=args.length?resolve(args[1]):null;
  if(dest)mkdirSync(dest,{recursive:true});
  const result=buildPhysical(rows,...data.slice(1).map(s=>JSON.parse(s)),(path,s)=>{
    if(dest)writeFileSync(join(dest,path),s);
    return {path,sha256:sha256(s),bytes:Buffer.byteLength(s)};
  });
  const manifest=JSON.parse(readFileSync(new URL('physical-modules.json',import.meta.url),'utf8'));
  if(JSON.stringify(result)!==JSON.stringify(manifest))throw new Error('Generated corpus disagrees with registered file hashes');
  console.log(JSON.stringify(result.statistics,null,2));
}

if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)) main();
