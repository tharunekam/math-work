import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import assert from 'node:assert/strict';
const sha=(b)=>createHash('sha256').update(b).digest('hex');
function generateRows(envelopes, masks) {
  const verts=[...Array(13).keys()], bit=(m,i)=>(m>>i)&1;
  const fract=s=>s.includes('/')?s.split('/').map(Number):[Number(s),1];
  const F={
    2:{family:'two',pn:26,pd:41,D:82,high:10,low:4,rn:32,rd:1025,on:1,od:82},
    1:{family:'one',pn:143,pd:248,D:248,high:32,low:11,rn:121,rd:6200,on:15,od:992},
    3:{family:'three',pn:13,pd:28,D:28,high:4,low:1,rn:31,rd:700,on:1,od:112}
  };
  const rows=envelopes.map(e=>{
    const f=F[e.pieces.length],m=e.support;
    if(!f||e.denominator!==16900)throw Error('piece data');
    const fits=([a,b,p])=>{
      const [an,ad]=fract(a),[bn,bd]=fract(b);
      return an*f.pd<=f.pn*ad && f.pn*bd<=bn*f.pd &&
        (p[0]*f.pd*f.pd+p[1]*f.pn*f.pd+p[2]*f.pn*f.pn)*f.od===16900*f.pd*f.pd*f.on;
    };
    const choice=e.attaining.find(fits);
    if(!choice)throw Error('missing attaining source '+m);
    const [lo,hi,poly,full,pivot]=choice,D=f.D;
    const center=verts.map(i=>bit(m,i)?f.high:f.low);
    if(!verts.every(i=>center[i]*130*f.pd===D*(bit(m,i)?26*f.pd-16*f.pn:10*f.pn)))throw Error('ray center');
    const selected=verts.map(i=>bit(full,i)?center[i]:0);
    const residual=D/2-selected.reduce((a,b)=>a+b,0);
    if(bit(full,pivot)||residual<0||residual>center[pivot])throw Error('source pivot');
    selected[pivot]=residual;
    const E=verts.reduce((a,i)=>a+verts.reduce((b,j)=>b+bit(masks[i],j)*selected[i]*selected[j],0),0);
    if(E*f.od!==2*f.on*D*D || 50*f.rd*E+25*f.rn*D*D!==2*f.rd*D*D)throw Error('radius identity');
    if(center.reduce((a,b)=>a+b,0)!==D || 2*selected.reduce((a,b)=>a+b,0)!==D)throw Error('mass');
    return {support:m,family:f.family,full,pivot,residual,parameter:[f.pn,f.pd],radius:[f.rn,f.rd],
      minimum_unordered:[f.on,f.od],denominator:D,center,selected,ordered_energy_numerator:E,
      source_interval:[lo,hi],source_polynomial:poly};
  }).sort((a,b)=>a.support-b.support);
  const all=[];
  for(let m=0;m<8192;m++){
    const s=verts.filter(j=>bit(m,j));
    if(s.length===5&&s.every(i=>s.reduce((a,j)=>a+bit(masks[i],j),0)===2))all.push(m);
  }
  if(JSON.stringify(all)!==JSON.stringify(rows.map(r=>r.support)))throw Error('signed family coverage');
  return rows;
}
const [envelopes,bridgePath,templatePath,out]=process.argv.slice(2);
const raw=readFileSync(envelopes),bridge=readFileSync(bridgePath);
assert.equal(sha(raw),'b5061c29ed4f590575eb853270e173226f0908921b905a23d06cc326ef6ffc9d');
const gitBlob=createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
assert.equal(gitBlob,'c0c276b7d2927b8d8583e7e788bc1ed767eb6e96');
assert.equal(sha(bridge),'779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3');
const prefix=bridge.toString().split('namespace W113Vega13.FlatVega\n').at(-1);
const masks=JSON.parse(prefix.match(/def masks : Fin 13 → ℕ := !([^\n]+)/)[1]);
const rows=generateRows(JSON.parse(raw),masks),lines=rows.map((r,i)=>'  | '+i+' => ⟨'+r.support+',.'+r.family+','+r.full+','+r.pivot+','+r.residual+'⟩').join('\n');
const result=readFileSync(templatePath,'utf8').replace('ENTRIES',lines);
const meta={registered_input_commit:'18bf1c2ddeae1ef91d2b2fada648747b70600d0a',registered_input_path:'research/math-fleet/workers/w113/notes/vega-uniform/cycle-envelope/all-cycles.json',registered_input_git_blob:gitBlob,registered_input_sha256:sha(raw),original_bridge_sha256:sha(bridge),source_sha256:sha(result),theorem:'VegaCycleBalls.all_original_balls',family_counts:{two:52,one:4,three:10},rows};
writeFileSync(join(out,'CycleRayBalls.lean'),result);
writeFileSync(join(out,'centers.json'),JSON.stringify(meta,null,2)+'\n');
