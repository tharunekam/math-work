#!/usr/bin/env node
'use strict';
// Standard Node.js, no network. Inputs are Lalonde's original graph6 files, optionally gzipped.
// node check_thirty.cjs crit_11_5.g6 crit_12_5.g6 [crit_13_5.g6.gz] > result.json
const fs = require('node:fs'), crypto = require('node:crypto');
const readline = require('node:readline'), zlib = require('node:zlib');
const expected = {
  11: [4008, 'e9c383303affa4a53b6b4454d7becf0e7d78b4e8a685c17ef5027f6ce3f848c4'],
  12: [147753, '8556c2547d2ea65b9e866f413b42108e00f963540f6c5b75062864c241239063'],
  13: [8311809, '732a99352f1d654dc4852423fc98dac4a985d081427afb5ccb4f89ed1713726a']
};
const bitCount = Array.from({length:128},(_,i) => i >= 63 && i <= 126 ? (i-63).toString(2).replace(/0/g,'').length : -1000);

function decode30(s){
 const n=s.charCodeAt(0)-63,b=[...s.slice(1)].map(x=>(x.charCodeAt(0)-63).toString(2).padStart(6,'0')).join('');
 if(s.length!==1+Math.ceil(n*(n-1)/12)||b.length< n*(n-1)/2||b.slice(n*(n-1)/2).includes('1'))throw Error('malformed graph6');
 const m=Array.from({length:n},()=>Array(n).fill(0));let k=0;
 for(let j=1;j<n;j++)for(let i=0;i<j;i++)m[i][j]=m[j][i]=+b[k++];return m;
}
function geometry30(m){
 const n=m.length,E=[],F=[],fe=[],pairs=new Map;let k4=false;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(m[i][j]){pairs.set(i*n+j,E.length);E.push([i,j]);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(m[i][j])for(let k=j+1;k<n;k++)if(m[i][k]&&m[j][k]){
  F.push([i,j,k]);fe.push([pairs.get(i*n+j),pairs.get(i*n+k),pairs.get(j*n+k)]);
  for(let l=k+1;l<n;l++)if(m[i][l]&&m[j][l]&&m[k][l])k4=true;
 }return{e:E,F,fe,k4};
}
function fold(g,ids){const L=g.e.length,idsmap=Array.from({length:L},()=>[]),edges=g.fe;for(const id of ids)for(const a of edges[id])for(const b of edges[id])if(a!==b&&!idsmap[a].includes(b))idsmap[a].push(b);const a=new Int8Array(L);a.fill(-1);let calls=0;function go(assigned,used){calls++;if(assigned===L)return true;let best=-1,bs=-1,bd=-1,bm;for(let i=0;i<L;i++)if(a[i]<0){let m=0;for(const nb of idsmap[i])if(a[nb]>=0)m|=1<<a[nb];if(m===7)return false;const sat=(m&1)+((m>>1)&1)+((m>>2)&1),deg=idsmap[i].length;if(sat>bs||(sat===bs&&deg>bd)){best=i;bs=sat;bd=deg;bm=m;}}for(let c=0;c<Math.min(3,used+1);c++)if(!(bm&(1<<c))){a[best]=c;if(go(assigned+1,Math.max(used,c+1)))return true;a[best]=-1;}return false;}return{colourable:go(0,0),nodes:calls,colour:[...a].join("")};}
function graph6encode(m){const n=m.length;let b="";for(let j=1;j<n;j++)for(let i=0;i<j;i++)b+=m[i][j]?"1":"0";while(b.length%6)b+="0";let s=String.fromCharCode(n+63);for(let i=0;i<b.length;i+=6)s+=String.fromCharCode(63+parseInt(b.slice(i,i+6),2));return s;}
function foldTree(g,ids){const E=g.e.length,nbs=Array.from({length:E},()=>new Set);for(const id of ids)for(const x of g.fe[id])for(const y of g.fe[id])if(x!==y)nbs[x].add(y);const c=Array(E).fill(-1);g.fe[ids[0]].forEach((x,i)=>c[x]=i);const code=[];function branch(){let best=-1,avail=3,n=0;for(let i=0;i<E;i++)if(c[i]<0){const ok=[0,1,2].filter(z=>![...nbs[i]].some(j=>c[j]===z));if(best<0||ok.length<avail||(ok.length===avail&&nbs[i].size>n)){best=i;avail=ok.length;n=nbs[i].size;}}if(best<0)throw Error("folded");code.push(best);for(const z of [0,1,2])if(![...nbs[best]].some(j=>c[j]===z)){c[best]=z;branch();c[best]=-1;}}branch();return code;}
function check18(g,fold){
 let tests=0,bad=0,found=null;
 function visit(ids,at){if(found)return;tests++;if(fold(g,ids).colourable)return;bad++;
  if(ids.length<=18){found=ids.slice();return;}for(let d=at;d<ids.length;d++)visit(ids.slice(0,d).concat(ids.slice(d+1)),d);
 }
 visit(g.F.map((_,i)=>i),0);
 return{visited:tests,nonfolding_nodes:bad,found};
}
function analyze30(entries,fold){
 const cores=entries.map(x=>({...x,g:geometry30(decode30(x.code))}));const work=new Map;
 for(const {code,g,line,n} of cores){const e=g.e.length;if(e<29)throw Error('support below 29: separate classification no longer applies');if(e>30||g.k4)throw Error('bad base');work.set(code,{source:code,type:'critical'});}
 for(const {code,g} of cores){if(g.e.length!==29)continue;const m=decode30(code),n=m.length;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!m[i][j]){m[i][j]=m[j][i]=1;const h=geometry30(m);if(!h.k4){const s=graph6encode(m);if(!work.has(s))work.set(s,{source:code,type:'one_extra_edge',added:[i,j]});}m[i][j]=m[j][i]=0;}}
 const rows=[];for(const [s,origin] of work){const m=decode30(s),g=geometry30(m);if(g.e.length!==30)continue;const r=check18(g,fold);const record={graph6:s,vertices:m.length,edges:g.e.length,triangles:g.F.length,...origin,search_calls:r.visited,nonfolding_nodes:r.nonfolding_nodes,found:r.found};if(r.found){record.edge_order=g.e;record.face_order=g.F;record.normalized_refutation_preorder=foldTree(g,r.found);}rows.push(record);}
 return rows;
}

async function scan(n,file){
 const [count,checksum]=expected[n],sha=crypto.createHash('sha256');
 const stored=fs.createReadStream(file); const stream=file.endsWith('.gz')?stored.pipe(zlib.createGunzip()):stored;
 stream.on('data',piece=>sha.update(piece));
 const rows=readline.createInterface({input:stream,crlfDelay:Infinity});
 const kept=[];let line=0;
 for await(const code of rows){line++;
  if(code.charCodeAt(0)!==n+63||code.length!==1+Math.ceil(n*(n-1)/12))throw Error('bad graph6 row length or order: '+line);
  let e=0;for(let k=1;k<code.length;k++){const pc=bitCount[code.charCodeAt(k)];if(!(pc>=0))throw Error('bad graph6 data');e+=pc;}
  if(e>30)continue;const g=geometry30(decode30(code));
  if(g.e.length!==e)throw Error('padding disagreement');if(!g.k4)kept.push({code,line,n});
 }
 const actual=sha.digest('hex');if(line!==count||actual!==checksum)throw Error('untrusted or truncated input, order '+n+': '+line+' '+actual);
 return {input:{order:n,records:line,uncompressed_sha256:actual},kept};
}
async function main(){
 const argv=process.argv.slice(2);if(argv.length!==2&&argv.length!==3)throw Error('usage: node check_thirty.cjs crit_11_5.g6 crit_12_5.g6 [crit_13_5.g6.gz]');
 const scans=[];for(let i=0;i<argv.length;i++)scans.push(await scan(11+i,argv[i]));
 const bases=scans.flatMap(x=>x.kept);
 const rows=analyze30(bases,fold);
 const out={scope:'Effective edge support exactly 30; all edge-critical base hosts from the listed orders, with at most one extra edge. Only a three-input run includes order 13. No Lean verification is claimed.',inputs:scans.map(x=>x.input),
 critical_29_or_30:bases,rows,
 totals:{candidates:rows.length,critical:rows.filter(x=>x.type==='critical').length,one_extra_edge:rows.filter(x=>x.type==='one_extra_edge').length,search_calls:rows.reduce((a,x)=>a+x.search_calls,0),nonfolding_nodes:rows.reduce((a,x)=>a+x.nonfolding_nodes,0),witness_hosts:rows.filter(x=>x.found).length}};
 process.stdout.write(JSON.stringify(out,null,2)+'\n');
}
main().catch(error=>{console.error(error);process.exitCode=1;});
