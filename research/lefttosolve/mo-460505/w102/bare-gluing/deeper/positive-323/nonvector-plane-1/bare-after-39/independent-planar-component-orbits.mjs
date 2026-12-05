import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
export function independentlyCheckComponents(codes,expected) {
 const P=2**23,pts=Array.from({length:27},(_,p)=>[p%3,Math.floor(p/3)%3,Math.floor(p/9)]),active=pts.map((_,i)=>i).filter(p=>![0,1,3,9].includes(p));
 const decode=n=>{const q=new Uint8Array(27),lo=n%P,hi=Math.floor(n/P);active.forEach((a,k)=>q[a]=((lo>>k)&1)+2*((hi>>k)&1));return q;};
 const pack=t=>{let u=0,v=0;for(let j=0;j<23;j++){const x=t[active[j]];if(x===1)u+=2**j;else if(x===2)v+=2**j;}return u+P*v;};
 const tadd=(x,y)=>{const a=pts[x],b=pts[y];return (a[0]+b[0])%3+3*((a[1]+b[1])%3)+9*((a[2]+b[2])%3);},adding=pts.map((_,i)=>pts.map((_,j)=>tadd(i,j)));
 const K=new Set(codes),classOf=new Map(),values=codes.map(decode),records=[];
 for(const ref of expected.orbits){
  const f=decode(ref.representative),members=new Set(),raw=new Uint8Array(27);
  for(let a=1;a<27;a++)for(let b=1;b<27;b++)for(let c=1;c<27;c++){
   const u=pts[a],v=pts[b],w=pts[c],det=u[0]*(v[1]*w[2]-v[2]*w[1])-v[0]*(u[1]*w[2]-u[2]*w[1])+w[0]*(u[1]*v[2]-u[2]*v[1]);
   if(!(det%3))continue;const m=[];for(const [x,y,z]of pts){let i=0;for(const [t,base]of [[x,a],[y,b],[z,c]])for(let pad=0;pad<t;pad++)i=adding[i][base];m.push(i);}
   for(let h=0;h<27;h++){
    const w0=f[h],dx=(3+f[adding[h][a]]-w0)%3,dy=(3+f[adding[h][b]]-w0)%3,dz=(3+f[adding[h][c]]-w0)%3;
    for(const i of active){const z=pts[i];raw[i]=(18+f[adding[h][m[i]]]-w0-dx*z[0]-dy*z[1]-dz*z[2])%3;}
    const one=pack(raw),two=Math.floor(one/P)+P*(one%P);members.add(one);members.add(two);
   }
  }
  if(members.size!==ref.size)throw Error('Independent orbit size '+members.size);for(const m of members){if(!K.has(m)||classOf.has(m))throw Error('Missing scalar or overlapping affine classes');classOf.set(m,ref.representative);}
  const allowed=[],tmp=new Uint8Array(27),op=new Uint8Array(27);
  for(let i=0;i<codes.length;i++){const u=values[i];for(const j of active){tmp[j]=(u[j]+f[j])%3;op[j]=(3+u[j]-f[j])%3;}if(K.has(pack(tmp))&&K.has(pack(op)))allowed.push({c:codes[i],u});}
  const allowedSet=new Set(allowed.map(x=>x.c));let validOrdered=0;
  for(const g of allowed)for(const h of allowed){
   for(const j of active){tmp[j]=(g.u[j]+h.u[j])%3;op[j]=(3+g.u[j]-h.u[j])%3;}if(allowedSet.has(pack(tmp))&&allowedSet.has(pack(op)))validOrdered++;
  }
  if(validOrdered%432)throw Error('Non-integral number of spaces');records.push({f:ref.representative,orbit:members.size,first_extensions:allowed.length,ordered_extended_bases:validOrdered,three_spaces:validOrdered/432});
 }
 if(classOf.size!==codes.length)throw Error('Unaccounted scalar function');return records;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [bin,computed,out]=process.argv.slice(2);if(!out)throw Error('Expected NORMALIZED_CODE_BIN SPACE_RECORD OUTPUT');const b=readFileSync(bin),x=JSON.parse(readFileSync(computed));const codes=Array.from({length:b.length/6},(_,i)=>b.readUIntLE(i*6,6));const rows=independentlyCheckComponents(codes,x.scalar);if(rows.some((r,i)=>r.three_spaces!==x.component_spaces[i].three_spaces))throw Error('Plane incidence count mismatch');writeFileSync(out,JSON.stringify(rows)+'\n');}
