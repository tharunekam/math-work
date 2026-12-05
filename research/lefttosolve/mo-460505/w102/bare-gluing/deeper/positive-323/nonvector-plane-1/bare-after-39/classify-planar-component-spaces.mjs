import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
export function classifyScalarOrbits(codes) {
 const P=2**23,active=Array.from({length:27},(_,i)=>i).filter(x=>![0,1,3,9].includes(x)),coords=Array.from({length:27},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)]),at=new Int8Array(27).fill(-1);
 active.forEach((p,i)=>at[p]=i);
 function pack(v){let lo=0,hi=0;for(let i=0;i<active.length;i++){const x=v[active[i]];if(x===1)lo+=2**i;else if(x===2)hi+=2**i;}return lo+hi*P;}
 const quadratic=new Set();for(let k=0;k<729;k++){const m=Array.from({length:6},(_,i)=>Math.floor(k/3**i)%3);const f=coords.map(([x,y,z])=>(m[0]*x*(x-1)+m[1]*y*(y-1)+m[2]*z*(z-1)+m[3]*x*y+m[4]*x*z+m[5]*y*z)%3);quadratic.add(pack(f));}
 const form=(x,y,z)=>x%3+3*(y%3)+9*(z%3);
 const actions=[([x,y,z])=>form(y,x,z),([x,y,z])=>form(x,z,y),([x,y,z])=>form(x+y,y,z),([x,y,z])=>form(2*x,y,z),([x,y,z])=>form(x+1,y,z)];
 const perm=actions.map(f=>coords.map(v=>f(v)));
 const offsets=Array.from({length:81},(_,n)=>{const c=n%3,x=(Math.floor(n/3)%3-c+3)%3,y=(Math.floor(n/9)%3-c+3)%3,z=(Math.floor(n/27)-c+3)%3;return pack(coords.map(([i,j,k])=>(18-c-i*x-j*y-k*z)%3));});
 const modAdd=(a,b)=>{const u=a%P,v=Math.floor(a/P),x=b%P,y=Math.floor(b/P),z=~(u|v),w=~(x|y);return ((z&x)|(u&w)|(v&y))+P*((z&y)|(v&w)|(u&x));};
 const indexed=new Map(codes.map((c,i)=>[c,i])),used=new Uint8Array(codes.length),orbits=[];
 for(let at0=0;at0<codes.length;at0++)if(!used[at0]){
  const pending=[at0],values=[];used[at0]=1;
  for(let k=0;k<pending.length;k++){
   const idx=pending[k],base=codes[idx],lo=base%P,hi=Math.floor(base/P),entry=new Uint8Array(27);
   for(let i=0;i<active.length;i++)entry[active[i]]=((lo>>i)&1)+2*((hi>>i)&1);
   const nxt=[hi+P*lo];for(const a of perm){
    let u=0,v=0;for(let j=0;j<active.length;j++){const x=entry[a[active[j]]];if(x===1)u|=1<<j;else if(x===2)v|=1<<j;}
    const o=entry[a[0]]+3*entry[a[1]]+9*entry[a[3]]+27*entry[a[9]];
    nxt.push(modAdd(u+P*v,offsets[o]));
   }
   for(const m of nxt){const j=indexed.get(m);if(j===undefined)throw Error('Bent catalogue not closed under an affine generator');if(!used[j]){used[j]=1;pending.push(j);}}
  }
  orbits.push({representative:codes[at0],size:pending.length,quadratic:quadratic.has(codes[at0])});
 }
 return {normalized_codes:codes.length,symmetry:'input AGL(3,3), scalar negation, renormalization modulo affine output',orbits};
}
export function classifyBentSubspaces(codes,orbits) {
 const P=2**23,S=new Set(codes),opposite=q=>Math.floor(q/P)+(q%P)*P;
 function add(a,b){const u=a%P,v=Math.floor(a/P),x=b%P,y=Math.floor(b/P),z=~(u|v),w=~(x|y);return ((z&x)|(u&w)|(v&y))+P*((z&y)|(v&w)|(u&x));}
 const records=[];
 for(const o of orbits){
  const f=o.representative,nf=opposite(f),okay=new Set(),cosets=[],used=new Set();
  for(const g of codes)if(S.has(add(g,f))&&S.has(add(g,nf)))okay.add(g);
  for(const g of okay)if(!used.has(g)){
   const ls=[g,add(g,f),add(g,nf)];for(const h of [...ls,...ls.map(opposite)]){if(!okay.has(h)||used.has(h))throw Error('Malformed nonzero projective coset');used.add(h);}cosets.push(g);
  }
  const sets=new Map();let passingPairs=0;
  for(let i=1;i<cosets.length;i++)for(let j=0;j<i;j++){
   const g=cosets[i],h=cosets[j];if(!okay.has(add(g,h))||!okay.has(add(g,opposite(h))))continue;
   passingPairs++;
   const points=[0];for(const b of [f,g,h]){const n=points.length;for(const t of [b,opposite(b)])for(let k=0;k<n;k++)points.push(add(points[k],t));}
   points.sort((a,b)=>a-b);if(new Set(points).size!==27||points.slice(1).some(v=>!S.has(v)))throw Error('Bad component 3-space');const key=points.join(',');if(!sets.has(key))sets.set(key,{basis:[f,g,h],members:points});
  }
  if(passingPairs!==sets.size*6)throw Error('Bad projective line multiplicity');
  records.push({...o,compatible_vectors:okay.size,quotient_projective_points:cosets.length,projective_pair_trials:cosets.length*(cosets.length-1)/2,three_spaces:sets.size,spaces:[...sets.values()]});
 }
 return records;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [bin,output]=process.argv.slice(2);if(!output)throw Error('Expected NORMALIZED_CODES_BIN OUTPUT');const b=readFileSync(bin);if(b.length%6)throw Error('Truncated component encoding');const codes=Array.from({length:b.length/6},(_,i)=>b.readUIntLE(6*i,6));const scalar=classifyScalarOrbits(codes),component_spaces=classifyBentSubspaces(codes,scalar.orbits);writeFileSync(output,JSON.stringify({scalar,component_spaces})+'\n');}
