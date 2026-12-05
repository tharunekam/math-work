import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
export function normalizedBentFunctions() {
 const powers=Array.from({length:28},(_,i)=>3**i),points=Array.from({length:27},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)]),add=(a,b)=>((a%3+b%3)%3)+3*((Math.floor(a/3)%3+Math.floor(b/3)%3)%3)+9*((Math.floor(a/9)+Math.floor(b/9))%3),neg=a=>add(a,a);
 const d3=Array.from({length:13},()=>[]),directions=[];for(let i=1;i<27;i++)if(i<neg(i))directions.push(i);
 for(let i=0;i<13;i++)for(let x=0;x<27;x++)d3[i].push(add(x,directions[i]));
 const labels=Array.from({length:19683},(_,n)=>Uint8Array.from({length:9},(_,i)=>Math.floor(n/powers[i])%3)),enc=a=>a.reduce((s,v,i)=>s+v*powers[i],0);
 const perms=[];for(let a=1;a<9;a++)for(let b=1;b<9;b++)if((points[a][0]*points[b][1]-points[a][1]*points[b][0])%3)for(let c=0;c<9;c++){
  const perm=[];for(const [x,y]of points.slice(0,9)){let v=c;for(let i=0;i<x;i++)v=add(v,a);for(let j=0;j<y;j++)v=add(v,b);perm.push(v);}perms.push(perm);
 }
 function normalizedFace(a){const f=a[0],x=(a[1]-f+3)%3,y=(a[3]-f+3)%3;return a.map((v,i)=>(v+15-f-points[i][0]*x-points[i][1]*y)%3);}
 const seen0=new Set(),seen1=new Set(),first=[],second=[];
 for(let n=0;n<labels.length;n++){
  const t=labels[n];if(!t[0]&&!t[1]&&!t[3]&&!seen0.has(n)){
   first.push(n);for(const p of perms)seen0.add(enc(normalizedFace(p.map(i=>t[i]))));
  }
  if(!t[0]&&!seen1.has(n)){
   second.push(n);
   for(let h=0;h<9;h++){const k=t[h],r=Array.from({length:9},(_,i)=>(3+t[add(i,h)]-k)%3);seen1.add(enc(r));}
  }
 }
 const faceDirs=[1,3,4,5],H=[],bySig=new Map();
 for(let n=0;n<labels.length;n++){
  const t=labels[n],c=[];for(const d of faceDirs){const cnt=[0,0,0];for(let x=0;x<9;x++)cnt[(3+t[add(x,d)]-t[x])%3]++;c.push(cnt[0],cnt[1]);}
  H.push(c);const k=c.join();if(!bySig.has(k))bySig.set(k,[]);bySig.get(k).push(n);
 }
 const raw=[],seeds=[],support=new Set(),hist={},extraDirs=directions.map((d,i)=>[d,i]).filter(([d])=>d>=9).map(([,i])=>d3[i]);
 let matched=0;
 for(const i of first)for(const j of second){
  const key=H[i].map((n,t)=>9-n-H[j][t]);if(key.some(n=>n<0||n>9))continue;
  for(const k of bySig.get(key.join())||[]){
   matched++;const f=new Uint8Array(27);f.set(labels[i]);f.set(labels[j],9);f.set(labels[k],18);
   let ok=true;for(const dir of extraDirs){let zero=0,one=0;for(let x=0;x<27;x++){const d=(3+f[dir[x]]-f[x])%3;if(!d)zero++;else if(d===1)one++;if(zero>9||one>9){ok=false;break;}}if(!ok||zero!==9||one!==9){ok=false;break;}}
   if(ok){seeds.push([i,j,k]);raw.push(f);}
  }
 }
 const active=Array.from({length:27},(_,i)=>i).filter(x=>![0,1,3,9].includes(x));
 const pack=f=>{let lo=0,hi=0;for(let i=0;i<active.length;i++){const x=f[active[i]];if(x===1)lo+=2**i;else if(x===2)hi+=2**i;}return lo+8388608*hi;};
 const work=new Uint8Array(27),out=new Uint8Array(27);
 for(const f of raw)for(const p of perms)for(let h=0;h<9;h++){
  for(let z=0;z<3;z++){const shift=z===0?0:z===1?h:neg(h);for(let u=0;u<9;u++)work[z*9+u]=f[z*9+add(p[u],shift)];}
  const c=work[0],x=(work[1]-c+3)%3,y=(work[3]-c+3)%3,z=(work[9]-c+3)%3;
  for(let v=0;v<27;v++)out[v]=(work[v]+18-c-points[v][0]*x-points[v][1]*y-points[v][2]*z)%3;
  support.add(pack(out));
 }
 return {normalizing_zero_points:[0,1,3,9],face_orbits:first.length,second_face_translation_orbits:second.length,horizontal_trials:matched,seed_triples:seeds,count:support.size,normalized_codes:[...support].sort((a,b)=>a-b)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [out]=process.argv.slice(2);if(!out)throw Error('Expected OUTPUT_PREFIX');const r=normalizedBentFunctions(),b=Buffer.alloc(6*r.normalized_codes.length);r.normalized_codes.forEach((v,i)=>b.writeUIntLE(v,6*i,6));delete r.normalized_codes;r.encoding='two packed 23-bit masks, f=1 in low bits and f=2 in high bits; unsigned six-byte little-endian codes in numeric order';r.code_sha256=createHash('sha256').update(b).digest('hex');writeFileSync(out+'.bin',b);writeFileSync(out+'.json',JSON.stringify(r)+'\n');}
