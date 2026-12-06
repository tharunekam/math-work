import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {recordTable,gcd,root,model,halves,twoTorsionData,key,rat,parse,plusR,times,splitGraph} from './verify-record-isogeny-descent.mjs';
function inputFour(field){
 const a1=field.lhs.includes('xy')?1n:0n,a3=field.lhs.endsWith('+y')?1n:0n;
 const clean=x=>x.replace(/\\\s*/g,'').replace(/,\s*6\s*$/,'').trim();
 function point(values){let [x,y]=values.map(clean).map(parse);y=plusR(times(y,8n),plusR(times(x,4n*a1),[4n*a3,1n]));x=times(x,4n);const z=root(x[1]);if(z*z!==x[1]||z**3n!==y[1])throw Error('weighted point');return [x[0],y[0],z];}
 const ts=field.tor.map(point),gs=field.gen.map(point),rs=ts.filter(P=>!P[1]).map(P=>{if(P[2]!==1n)throw Error('integer roots');return P[0];}).sort((a,b)=>a<b?-1:1);
 if(rs.length===2&&ts.length===6){const [x,y,z]=ts.find(P=>P[1]),z2=z*z,v=(x-rs[0]*z2)*(x-rs[1]*z2);
   if(!v||y*y%v||(x-y*y/v)%z2)throw Error('omitted torsion root');const root=(x-y*y/v)/z2;rs.push(root);rs.sort((a,b)=>a<b?-1:1);ts.push([root,0n,1n]);}const M=model(rs);
 if(rs.length!==3||ts.length!==7)throw Error('listed torsion');
 for(const P of [...ts,...gs])M.check(P);
 const n=(ts.length+1)/2;
 function order(P){let Q=null;for(let i=1;i<=n;i++){Q=M.add(Q,P);if(!Q)return i;}return 0;}
 const T=ts.find(P=>order(P)===n);if(!T)throw Error('torsion exponent');
 const reps=[null];for(let i=1;i<n/2;i++)reps.push(M.add(reps.at(-1),T));
 const full=reps.flatMap(P=>[P,...rs.map(r=>M.add(P,[r,0n,1n]))]);
 if(full.length!==ts.length+1||new Set(full.map(key)).size!==full.length||ts.some(P=>!full.some(Q=>key(P)===key(Q))))throw Error('torsion basis');
 return {author:field.author,roots:rs.map(String),gs:gs.map(P=>P.map(String)),tor:ts.map(P=>P.map(String)),reps:reps.map(P=>P&&P.map(String))};
}

function kummerSaturation(field){
 const E=model(field.roots),rs=E.rs,G=field.gs.map(p=>p.map(BigInt)),{tors}=twoTorsionData(E),xs=[...G,...tors],signs=xs.map(()=>0n);
 let nbits=0;
 function rad(P,i){if(!P)return 1n;const [x,,z]=P,t=x-rs[i]*z*z;return t||((rs[i]-rs[(i+1)%3])*(rs[i]-rs[(i+2)%3]));}
 for(let i=0;i<3;i++){
  const vals=xs.map(P=>rad(P,i));for(let j=0;j<vals.length;j++)if(vals[j]<0n)signs[j]|=1n<<BigInt(nbits);nbits++;
  let basis=[...new Set(vals.map(n=>n<0n?-n:n).filter(n=>n>1n))];
  function split(){for(let a=0;a<basis.length;a++)for(let b=0;b<a;b++){
   const A=basis[a],B=basis[b],g=gcd(A,B);if(g===1n)continue;
   basis=[...new Set([...basis.filter((_,j)=>j!==a&&j!==b),g,A/g,B/g].filter(n=>n>1n))];return true;}return false;}
  while(split()){}
  const rem=vals.map(n=>n<0n?-n:n);
  for(const g of basis){const rr=root(g),square=rr*rr===g;
   for(let j=0;j<rem.length;j++){let parity=false;while(rem[j]%g===0n){parity=!parity;rem[j]/=g;}if(parity&&!square)signs[j]|=1n<<BigInt(nbits);}
   if(!square)nbits++;}
  if(rem.some(n=>n!==1n))throw Error('gcd basis');
 }
 const shift=new Map();for(let j=0;j<tors.length;j++)shift.set(signs[G.length+j],tors[j]);
 const eligible=new Map();
 for(let mask=1;mask<2**G.length;mask++){let sig=0n;for(let j=0;j<G.length;j++)if(mask>>j&1)sig^=signs[j];if(shift.has(sig))eligible.set(mask,shift.get(sig));}
 const basis=[];
 for(let m of eligible.keys()){for(const row of basis)if(m>>row.p&1)m^=row.m;if(!m)continue;let p=0;while(!(m>>p&1))p++;
  for(const row of basis)if(row.m>>p&1)row.m^=m;basis.push({p,m});basis.sort((a,b)=>a.p-b.p);}
 if(eligible.size+1!==2**basis.length)throw Error('eligible mask count');
 const gs=G.slice();
 for(const z of basis){if(!eligible.has(z.m))throw Error('missing reduced pivot');let P=eligible.get(z.m);
  for(let j=0;j<G.length;j++)if(z.m>>j&1)P=E.add(P,G[j]);const H=halves(E,P);if(!H.length)throw Error('rational half');
  gs[z.p]=H[0];}
 return {author:field.author,index:2**basis.length,basis:basis.map(v=>v.m),roots:field.roots,gs:gs.map(P=>P.map(String)),torsion:tors.length,kernel:field.kernel,kummerBits:nbits};
}

export {kummerSaturation,inputFour};
export async function fourSources(directory){
 const original=JSON.parse(readFileSync(new URL('../two-by-four-record-origins.json',import.meta.url),'utf8')),out=[];
 for(const t of original.tables){let bytes;if(directory)bytes=readFileSync(join(directory,t.name));else{const r=await fetch('https://raw.githubusercontent.com/dujella/dujella.github.io/'+original.sourceCommit+'/tors/'+t.name);if(!r.ok)throw Error('record table');bytes=Buffer.from(await r.arrayBuffer());}
  assert.equal(bytes.length,t.bytes);assert.equal(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex'),t.gitBlob);
  out.push(...recordTable(bytes.toString('utf8')).map(inputFour));}
 return out;
}
export function runFour(rows){assert.equal(rows.length,110);return rows.map(r=>{const g=splitGraph(r);assert.equal(g.length,2);return kummerSaturation(g[1]);});}
if(import.meta.url===pathToFileURL(process.argv[1]).href){const data=runFour(await fourSources(process.argv[2]));
 assert.deepEqual(data,JSON.parse(readFileSync(new URL('./two-by-four-quotient-descent.json',import.meta.url),'utf8')));
 console.log('110 split quotient graphs, Kummer matrices and rational lift bases verified.');
}
