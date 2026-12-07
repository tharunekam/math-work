#!/usr/bin/env node
'use strict';
// Independent, exact-four-attachment replay. No network, packages, or external solver.
// Modes: graph9.g6 (all 274668 graphs) OR the frozen table cores-9.json.
const fs=require('node:fs'),crypto=require('node:crypto');
function census13bases(raw){
 const found=[]; let small=0,free=0;for(let line=0;line<raw.length;line++){
 const s=raw[line];let bits="";for(const c of s.slice(1))bits+=(c.charCodeAt(0)-63).toString(2).padStart(6,"0");if(bits.length!==36)throw Error("graph6 order-9 length");
 const edgecount=bits.replace(/0/g,"").length;if(edgecount>14)continue;small++;
 let E=0;const adj=Array(9).fill(0);for(let b=1;b<9;b++)for(let a=0;a<b;a++){const i=b*(b-1)/2+a;if(bits[i]==="1"){E+=2**i;adj[a]|=1<<b;adj[b]|=1<<a;}}
 let K4=false;for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)if(adj[a]&(1<<b)){const both=adj[a]&adj[b];for(let v=0;v<9;v++)if((both&(1<<v))&&(both&adj[v]))K4=true;}if(K4)continue;free++;
 const ord=adj.map((mask,i)=>({i,d:mask.toString(2).replace(/0/g,"").length})).sort((a,b)=>b.d-a.d).map(o=>o.i);
 const classes=[0,0,0];function three(at){if(at===9)return true;const i=ord[at];for(let c=0;c<3;c++){if(classes[c]&adj[i])continue;classes[c]|=1<<i;if(three(at+1))return true;classes[c]^=1<<i;if(!classes[c])break;}return false;}if(three(0))continue;found.push({line:line+1,graph6:s,core:E,edges:edgecount});}
 return{graphs_at_most_14_edges:small,k4_free_candidates:free,bases:found};}
function independent13(E){
 const m=Array.from({length:9},()=>Array(9).fill(0)),F=[];let e=0;
 for(let j=1;j<9;j++)for(let i=0;i<j;i++){const t=Math.floor(E/2**(j*(j-1)/2+i))%2;m[i][j]=m[j][i]=t;e+=t;}
 if(e>14)return null;
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)if(m[a][b])for(let c=b+1;c<9;c++)if(m[a][c]&&m[b][c])F.push((1<<a)|(1<<b)|(1<<c));
 const slack=14-e,opts=[];for(let s=0;s<512;s++){const n=s.toString(2).replace(/0/g,"").length;if(n<4||n>4+slack||F.some(t=>(t&s)===t))continue;opts.push({s,w:n-4,block:0n});}
 const color=[],paints=[];function grow(v,used){if(v===9){if(used<4)throw Error("unexpected three-colourable core");let pixels=[0,0,0,0];color.forEach((c,i)=>pixels[c]|=1<<i);paints.push(pixels);return;}for(let c=0;c<Math.min(4,used+1);c++){let ok=true;for(let i=0;i<v;i++)if(m[i][v]&&color[i]===c){ok=false;break;}if(ok){color[v]=c;grow(v+1,Math.max(used,c+1));}}}grow(0,0);
 const allowed=paints.map((p,j)=>({j,opts:opts.map((o,i)=>p.every(z=>(z&o.s)!==0)?i:-1).filter(i=>i>=0)})).sort((a,b)=>a.opts.length-b.opts.length);
 for(let k=0;k<allowed.length;k++)for(const i of allowed[k].opts)opts[i].block|=1n<<BigInt(k);
 const all=(1n<<BigInt(allowed.length))-1n, memo=new Set;let calls=0;
 const degree=m.map(row=>row.reduce((a,b)=>a+b,0)), every=opts.map((o,i)=>i);
 function solve(uncovered,slots,remaining,deg){calls++;
  let required=0,deficit=0;for(let i=0;i<9;i++){const need=Math.max(0,4-deg[i]);if(need>slots)return null;if(need===slots&&slots>0)required|=1<<i;deficit+=need;}
  if(deficit>4*slots+remaining)return null;
  if(slots===0)return uncovered===0n&&remaining===0 ? [] : null;
  const key=slots+"/"+remaining+"/"+uncovered.toString(16)+"/"+deg.map(d=>Math.min(4,d)).join("");if(memo.has(key))return null;
  const candidates=uncovered===0n?every:allowed[(uncovered & -uncovered).toString(2).length-1].opts;
  for(const i of candidates){const o=opts[i];if(o.w>remaining||(o.s&required)!==required)continue;
    const next=deg.map((d,i)=>d+((o.s>>i)&1));
    const ans=solve(uncovered&~o.block,slots-1,remaining-o.w,next);if(ans!==null)return [o.s,...ans];
  }memo.add(key);return null;}
 const witness=solve(all,4,slack,degree);return{core:E,edges:e,normalised_four_colourings:paints.length,admissible_masks:opts.length,search_calls:calls,failed_states:memo.size,cover:witness};
}
function main(){
 if(process.argv.length!==3)throw Error('usage: node independent_thirteen.cjs graph9.g6 | cores-9.json');
 const f=process.argv[2],raw=fs.readFileSync(f),digest=crypto.createHash('sha256').update(raw).digest('hex');
 let mode,base,summary;const data=raw.toString('utf8');
 if(digest==='839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123'){
  mode='complete-geng-order-nine';const all=data.slice(0,-1).split('\n');
  if(!data.endsWith('\n')||all.length!==274668||all.some(row=>!/^H[?-~]{6}$/.test(row)))throw Error('noncanonical file');
  const pick=census13bases(all);base=pick.bases;summary={records:all.length,graphs_at_most_14_edges:pick.graphs_at_most_14_edges,k4_free_candidates:pick.k4_free_candidates};
 }else if(digest==='a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9'){
  mode='frozen-four-chromatic-nine-table';const all=JSON.parse(data);if(!Array.isArray(all)||all.length!==14664)throw Error('bad frozen table');
  base=all.filter(c=>c.toString(2).replace(/0/g,'').length<=14).map(core=>({core}));summary={records:all.length};
 }else throw Error('unknown input sha256: '+digest);
 const rows=base.map(b=>({...b,...independent13(b.core)}));
 const states=rows.reduce((a,v)=>a+v.failed_states,0),calls=rows.reduce((a,v)=>a+v.search_calls,0);
 const out={scope:'Order 13, 30 edges, K4-free graph of minimum degree at least four with an independent set of four vertices.',
 input:{mode,sha256:digest,...summary},statistics:{bases:rows.length,search_calls:calls,memoized_failed_states:states,feasible_covers:rows.filter(v=>v.cover!==null).length},rows};
 process.stdout.write(JSON.stringify(out,null,2)+'\n');
}
main();
