import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';

export function projectInitialTables(record, forbiddenBytes) {
  const N=2187;
  function add(a,b){let x=0,k=1;while(a||b){x+=k*((a%3+b%3)%3);a=Math.floor(a/3);b=Math.floor(b/3);k*=3;}return x;}
  const neg=x=>add(x,x), sub=(x,y)=>add(x,neg(y)), rep=x=>Math.min(x,neg(x));
  const signed=new Map([[1,0]]), supports=[];
  for(const tri of record.specification){const points=tri.map((row,i)=>3*record.rows[row].reduce((v,d)=>v*3+d,0)+(record.phases[row]+Number(i===2))%3),t=points.reduce(add,0);
    const axes=points.map((p,i)=>rep(sub(p,points[(i+1)%3])));if(new Set([...axes,rep(t)]).size!==4)throw Error('degenerate original Bose orbit');
    for(const d of axes){if(signed.has(d)&&signed.get(d)!==t)throw Error('native signed conflict');signed.set(d,t);}supports.push([...axes,rep(t)]);}
  if(signed.size!==109||supports.length!==36)throw Error('incorrect original mark');
  const d=1297,t=1834;
  const span=w=>Array.from({length:27},(_,i)=>add([0,d,neg(d)][i%3],add([0,t,neg(t)][Math.floor(i/3)%3],[0,w,neg(w)][Math.floor(i/9)])));
  const dirs=Array.from({length:26},(_,i)=>i+1).filter(x=>rep(x)===x);
  const lines=new Map();for(const x of dirs)for(const y of dirs)if(y<x){const p=[x,y,rep(add(x,y)),rep(sub(x,y))].sort((a,b)=>a-b);lines.set(p.join(','),p);}
  const pieces=[];for(const l of lines.values())for(const hole of l)pieces.push({hole,axes:l.filter(x=>x!==hole)});
  const mark=Array(27).fill(0),local=[];
  function visit(start,used,chosen){if([...lines.values()].every(p=>chosen.some(({axes})=>axes.some(x=>p.includes(x))&&!axes.every(x=>p.includes(x))))){if(chosen.length!==3)throw Error('unexpected unsigned local partition');for(let s=0;s<(1<<chosen.length);s++){mark.fill(0);chosen.forEach(({hole,axes},i)=>{for(const x of axes)mark[x]=(s>>i)&1?neg(hole):hole;});local.push(dirs.map(x=>mark[x]));}}
    for(let i=start;i<pieces.length;i++){const item=pieces[i];if(item.axes.some(x=>used.has(x)))continue;visit(i+1,new Set([...used,...item.axes]),[...chosen,item]);}}
  visit(0,new Set(),[]);
  if(lines.size!==13||local.length!==3744||new Set(local.map(x=>x.join(','))).size!==3744)throw Error('local bank incomplete');
  const marked=local.filter(row=>row[0]===3);if(marked.length!==108)throw Error('signed mark');
  const seen=new Set(span(0)),six=[],two=[],ruledOut=[];let spaces=0,compatible=0;
  for(let w=1;w<N;w++){if(seen.has(w))continue;const p=span(w),A=new Set(p.map(rep));for(const x of p)seen.add(x);spaces++;
    if(supports.some(S=>S.some(a=>A.has(a))&&S.some(a=>!A.has(a))))continue;
    compatible++;for(const row of marked){const cells=dirs.map((a,i)=>[rep(p[a]),p[row[i]]]).sort((a,b)=>a[0]-b[0]);if(cells.some(([x,v])=>signed.has(x)&&signed.get(x)!==v))continue;six.push(cells);const e=cells.find(([x,v])=>{const i=N*x+v;return forbiddenBytes[i>>3]&(1<<(i&7));});if(e)ruledOut.push({cells,forbidden:e});else two.push(cells);}}
  if(seen.size!==N||spaces!==121||compatible!==1||six.length!==6||two.length!==2)throw Error('incorrect census '+[seen.size,spaces,compatible,six.length,two.length]);
  return {ambient_quotient_spaces:spaces,local_templates:local.length,local_marked_templates:marked.length,spaces_meeting_entire_native_support:compatible,after_native_signed:six.length,eliminated_by_prior_signed_cells:ruledOut,remaining:two};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const base=new URL('../../../', import.meta.url);
  const json=name=>JSON.parse(readFileSync(new URL(name,base)));
  const receipt=json('absolute-signed-623903.json');
  const cells=inflateSync(Buffer.from(receipt.bitmask_zlib_base64,'base64'));
  const sha=createHash('sha256').update(cells).digest('hex');
  if(sha!=='bdad80868953bcfc7ec45620d69a464c255069aeb0022831e524915c716c2101')throw Error('unrecognized prior signed mask');
  const result=projectInitialTables(json('direct-census.json').sample_record,cells);
  const rows=json('vector-1297-rare-models.json').filter(x=>x.t===1834).sort((a,b)=>a.template-b.template);
  if(JSON.stringify(rows.map(r=>r.template))!=='[1857,1861]')throw Error('different primary indices');
  const types=rows.map(r=>JSON.stringify(r.table.slice().sort((a,b)=>a[0]-b[0]))).sort();
  if(JSON.stringify(types)!==JSON.stringify(result.remaining.map(r=>JSON.stringify(r)).sort()))throw Error('different physical tables');
  console.log(JSON.stringify(result));
}
