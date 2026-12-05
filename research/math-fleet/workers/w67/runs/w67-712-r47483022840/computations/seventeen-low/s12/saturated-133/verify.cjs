'use strict';

function verify(catalogue, packets, changes){
 const counts={134:4881,135:89,136:4},hits={},repairs=new Map();
 for(const [r,k,masks] of changes){let id=220*r+k;if(repairs.has(id))throw Error('duplicate repair');repairs.set(id,masks);}
 const Ps=[],Ts=[],pIndex={};for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){pIndex[i+','+j]=Ps.length;Ps.push([i,j]);for(let k=j+1;k<12;k++)Ts.push([i,j,k]);}
 const incident=Ts.map(([a,b,c])=>[pIndex[a+','+b],pIndex[a+','+c],pIndex[b+','+c]]);
 const shapes=new Map(),alps=new Map();
 function shape(mask){
  if(shapes.has(mask))return shapes.get(mask);
  if(!Number.isInteger(mask)||mask<0||mask>4095)throw Error('subset mask');
  const V=Array.from({length:12},(_,i)=>i).filter(i=>mask>>i&1);if(V.length<3||V.length>5)throw Error('unsupported subset size');
  const P=Ps.map((vs,i)=>vs.every(v=>V.includes(v))?i:-1).filter(i=>i>=0),T=Ts.map((vs,i)=>vs.every(v=>V.includes(v))?i:-1).filter(i=>i>=0);
  const M=T.map(t=>incident[t].reduce((x,p)=>x|(1<<P.indexOf(p)),0));const s={V,P,T,M};shapes.set(mask,s);return s;
 }
 function opt(s,pattern){
  const key=s.V.length*1024+pattern;if(alps.has(key))return alps.get(key);
  let best=0;for(let g=0;g<(1<<s.P.length);g++){
   let n=g.toString(2).split('1').length-1;if(n<=best)continue;
   let ok=true;for(let j=0;j<s.M.length;j++)if((pattern>>j&1)&&((g&s.M[j])===s.M[j])){ok=false;break;}if(ok)best=n;
  }alps.set(key,best);return best;
 }
 const certs=new Map;
 for(const p of packets){
  const n=counts[p.edge_count];
  if(p.schema!=='w67-s12-pair-disjoint-core-cuts-v1'||!n||p.order!==12||p.max_RR_deficit!==p.edge_count-129||p.source!=='a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4'||p.first<0||p.stop>n||p.stop-p.first!==p.subsets.length)throw Error('bad packet');
  for(let i=p.first;i<p.stop;i++){let key=p.edge_count+'/'+i;if(certs.has(key))throw Error('repeated core');certs.set(key,p.subsets[i-p.first]);}
 }
 if(certs.size!==4974)throw Error('missing core');
 function prepare(blocks){const seen=new Set;return blocks.map(m=>{const s=shape(m);for(let p of s.P){if(seen.has(p))throw Error('witness lists overlap on a pair');seen.add(p);}return s;});}
 function value(blocks,at,cd){let cost=0;for(let e=0;e<66;e++)cost+=Math.max(0,4-cd[e]);
  for(const s of blocks){let pattern=0;for(let j=0;j<s.T.length;j++)pattern+=at[s.T[j]]*(2**j);
   cost-=5*opt(s,pattern);for(let e of s.P)cost+=9-cd[e]-Math.max(0,4-cd[e]);}return cost;}
 let changed=0,direct=0,lowest=1e6;
 for(let e of [134,135,136]){hits[e]=[0,0,0,0,0,0];const rows=catalogue['s12e'+e];if(rows.length!==counts[e])throw Error('catalogue count');
  for(let r=0;r<rows.length;r++){let data=rows[r];if(!/^[01]{220}$/.test(data)||data.split('1').length-1!==e)throw Error('input row');
   const at=Array.from(data,Number);const cd=Ps.map(([a,b])=>Ts.reduce((v,t,j)=>v+Number(at[j]&&t.includes(a)&&t.includes(b)),0));
   const id=e+'/'+r,blocks=prepare(certs.get(id));if(value(blocks,at,cd)<=e-129)throw Error('failed core '+id);
   hits[e][Math.max(0,...blocks.map(s=>s.V.length))]++;
   if(e!==134)continue;
   for(let k=0;k<220;k++)if(at[k]){at[k]=0;for(let p of incident[k])cd[p]--;
    let v=value(blocks,at,cd),id=220*r+k;if(v<=4){if(!repairs.has(id))throw Error('missing mandatory repair at '+r+'/'+k);v=value(prepare(repairs.get(id)),at,cd);repairs.delete(id);changed++;}else direct++;
    if(v<=4)throw Error('failed child '+r+'/'+k);lowest=Math.min(v,lowest);at[k]=1;for(let p of incident[k])cd[p]++;}
  }
 }
 if(direct+changed!==654054||repairs.size)throw Error('child coverage');
 return {parents:{rows:4974,excluded:4974,largest_subset_histograms:hits},children:{rows:direct+changed,immediate:direct,alternate:changed,minimum_RR_deficit:lowest},unresolved:[]};
}
if(require.main===module){const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');const [input,repairs,...names]=process.argv.slice(2),packed=fs.readFileSync(input);if(crypto.createHash('sha1').update('blob '+packed.length+'\0').update(packed).digest('hex')!=='a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4')throw Error('unregistered input');const d=JSON.parse(zlib.gunzipSync(packed)),packets=names.map(p=>JSON.parse(fs.readFileSync(p,'utf8')));console.log(JSON.stringify(verify(d,packets,JSON.parse(fs.readFileSync(repairs,'utf8'))),null,2));}
