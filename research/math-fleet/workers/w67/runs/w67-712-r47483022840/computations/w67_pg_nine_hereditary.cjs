// Run: node w67_pg_nine_hereditary.cjs w67_pg_six_budget14.stdout
function hereditary(input){
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const out=[];const emit=s=>out.push(s);
 const pow=Array.from({length:52},(_,i)=>2**i);
 const bits=x=>{const a=[];while(x){const lo=x%4294967296;if(lo){const i=31-Math.clz32(lo&-lo);a.push(i);x-=pow[i]}else{const hi=Math.floor(x/4294967296);const i=32+31-Math.clz32(hi&-hi);a.push(i);x-=pow[i]}}return a};
 const mod=x=>(x%3+3)%3;
 const det=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
 const pts=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if((a||b||c)===1)pts.push([a,b,c]);
 const pg=[];for(let m=0;m<8192;m++){let bs=bits(m);if(bs.length===3&&mod(det(...bs.map(i=>pts[i])))===0)pg.push(m)}
 assert(pts.length===13&&pg.length===52,"geometry");const pgIndex=new Map(pg.map((m,i)=>[m,i]));
 const maps=[];for(const a of pts)for(const b of pts)for(const c of pts)if(mod(det(a,b,c)))for(let s=1;s<=2;s++)for(let t=1;t<=2;t++){
   const perm=pts.map(v=>{const q=a.map((x,k)=>mod(x*v[0]+s*b[k]*v[1]+t*c[k]*v[2]));const z=q.find(x=>x!==0);return pts.findIndex(w=>w.every((x,k)=>x===mod(q[k]*z)))});
   assert(new Set(perm).size===13&&perm.every(i=>i>=0),"point perm");
   const g=pg.map(m=>pgIndex.get(bits(m).reduce((v,i)=>v+2**perm[i],0)));
   assert(new Set(g).size===52&&g.every(i=>i!==undefined),"triple perm");maps.push(g.map(i=>pow[i]));
 }
 assert(maps.length===5616,"group size");
 const orbit=d=>{const inds=bits(d),orb=new Set();for(const g of maps){let y=0;for(const i of inds)y+=g[i];orb.add(y)}return orb};
 let reps=[],allowed=new Set();for(const line of input.trim().split("\n")){const m=line.match(/^seed=(\d+) orbit=(\d+) rows=\d+ status=(-?1) nodes=\d+$/);if(!m)continue;let d=Number(m[1]),orb=orbit(d);assert(bits(d).length===6&&orb.size===Number(m[2]),"input orbit");for(const y of orb){assert(!allowed.has(y),"overlap");allowed.add(y)}reps.push(d)}
 assert(reps.length===91&&allowed.size===327444,"input count");emit(`size=6 reps=${reps.length} labelled=${allowed.size}`);
 for(let size=7;size<=9;size++){const next=new Set(),newReps=[];let attempts=0,passes=0,already=0;
  for(const d of reps){const base=new Set(bits(d));for(let i=0;i<52;i++)if(!base.has(i)){attempts++;const y=d+pow[i];if(next.has(y)){already++;continue}
    if(!bits(y).every(j=>allowed.has(y-pow[j])))continue;passes++;
    const orb=orbit(y);let min=y;for(const z of orb){assert(!next.has(z),"new orbit overlap");next.add(z);if(z<min)min=z}
    newReps.push(min);emit(`size=${size} seed=${min} orbit=${orb.size}`);
  }}
  emit(`size=${size} reps=${newReps.length} labelled=${next.size} attempts=${attempts} already=${already} new_orbits=${passes}`);
  reps=newReps;allowed=next;
 }
 return out.join("\n")+"\n";
}
if (typeof require !== 'undefined') process.stdout.write(hereditary(require('fs').readFileSync(process.argv[2],'utf8')));
