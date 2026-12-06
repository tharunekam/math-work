// Original-archive proof lifting, not solver work.
function decodeArchive(s){
 const assert=(x,m="invalid archive")=>{if(!x)throw Error(m)};
 function b64(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const ch of s){if(ch==="=")break;let k=tab.indexOf(ch);if(k<0){assert(/\s/.test(ch));continue;}b=(b<<6)|k;n+=6;if(n>=8){n-=8;a.push((b>>>n)&255);}}return Uint8Array.from(a);}
 function sha256(raw){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
 const a=new Uint8Array(Math.ceil((raw.length+9)/64)*64);a.set(raw);a[raw.length]=128;const v=new DataView(a.buffer);v.setUint32(a.length-8,Math.floor(raw.length*8/4294967296));v.setUint32(a.length-4,(raw.length*8)>>>0);
 const w=new Int32Array(64);for(let off=0;off<a.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getInt32(off+i*4);for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,J]=H;for(let i=0;i<64;i++){let t=(J+(r(E,6)^r(E,11)^r(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0;let u=((r(A,2)^r(A,13)^r(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t)|0;D=C;C=B;B=A;A=(t+u)|0;}for(const [i,x] of [A,B,C,D,E,F,G,J].entries())H[i]=(H[i]+x)|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
 }
 function gunzip(a){assert(a[0]===31&&a[1]===139&&a[2]===8);let p=10,flags=a[3];if(flags&4){let n=a[p]|a[p+1]<<8;p+=2+n;}if(flags&8)while(a[p++]);if(flags&16)while(a[p++]);if(flags&2)p+=2;let bit=p*8;const get=n=>{let x=0;for(let i=0;i<n;i++,bit++){assert(bit<(a.length-8)*8);x|=((a[bit>>>3]>>>(bit&7))&1)<<i;}return x;};
 function tree(lens){let counts=Array(16).fill(0),next=Array(16).fill(0),maps=Array.from({length:16},()=>new Map()),max=0;for(let l of lens)if(l){counts[l]++;max=Math.max(max,l);}let c=0;for(let l=1;l<=15;l++){c=(c+counts[l-1])<<1;next[l]=c;}for(let i=0;i<lens.length;i++){let l=lens[i];if(l)maps[l].set(next[l]++,i);}return ()=>{let c=0;for(let l=1;l<=max;l++){c=(c<<1)|get(1);if(maps[l].has(c))return maps[l].get(c);}throw Error("bad huffman");};}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const out=[];let last;do{last=get(1);let typ=get(2);if(typ===0){bit=(bit+7)&~7;let n=get(16);assert((n^get(16))===65535);while(n--)out.push(get(8));continue;}let l,d;if(typ===1){l=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));d=tree(Array(32).fill(5));}else{assert(typ===2);let nl=get(5)+257,nd=get(5)+1,nc=get(4)+4,cl=Array(19).fill(0),ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];for(let i=0;i<nc;i++)cl[ord[i]]=get(3);let h=tree(cl),ls=[];while(ls.length<nl+nd){let x=h();if(x<16)ls.push(x);else{let n=x===16?get(2)+3:x===17?get(3)+3:get(7)+11;let v=x===16?ls.at(-1):0;while(n--)ls.push(v);}}assert(ls.length===nl+nd);l=tree(ls.slice(0,nl));d=tree(ls.slice(nl));}
 while(true){let x=l();if(x<256){out.push(x);continue;}if(x===256)break;assert(x<=285);let n=lb[x-257]+get(le[x-257]),k=d();assert(k<30);let dist=db[k]+get(de[k]);assert(dist<=out.length);while(n--)out.push(out[out.length-dist]);}
 }while(!last);
 let trailer=new DataView(a.buffer,a.byteOffset+a.length-8,8),crc=0xffffffff;for(let x of out){crc^=x;for(let i=0;i<8;i++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}assert((~crc>>>0)===trailer.getUint32(0,true)&&out.length>>>0===trailer.getUint32(4,true),"gzip trailer");return Uint8Array.from(out);}
 function str(a){let s="";for(let i=0;i<a.length;i+=16384)s+=String.fromCharCode(...a.subarray(i,i+16384));return s;}
 const raw=b64(s),hash=sha256(raw),tar=gunzip(raw),records=[];for(let p=0;p+512<=tar.length;){let hdr=tar.subarray(p,p+512);if(!hdr[0])break;let name=str(hdr.subarray(0,100)).split("\0")[0],size=parseInt(str(hdr.subarray(124,136)).replace(/\0/g,"").trim(),8);assert(Number.isFinite(size)&&p+512+size<=tar.length);if(name.endsWith(".json.gz")){let rec=JSON.parse(str(gunzip(tar.subarray(p+512,p+512+size))));records.push(rec);}p+=512+Math.ceil(size/512)*512;}return {hash,records};
}
function toModules(records){
 const geometry=[];for(const [name,m,p] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++)geometry.push(`.${name} ${d-1} ${a}`);for(let d=1;d<140;d++)geometry.push(`.pair ${d-1}`);geometry.push(".end277",".end276",".witness");if(geometry.length!==21602)throw Error("geometry");
 const literal=x=>`(${Math.abs(x)-1}, ${x>0})`,list=a=>"["+a.join(", ")+"]";
 const chunks=[];for(let i=0;i<records.length;i+=5){let lines=[];for(const r of records.slice(i,i+5)){if(r.original_clauses!==21602||r.steps.at(-1)[0].length)throw Error("record");const cube=r.cube,cut=21602+cube.length,used=[...new Set(r.steps.flatMap(s=>s[1].filter(h=>h<=cut)))].sort((a,b)=>a-b),map=new Map(used.map((h,j)=>[h,j+1]));for(let k=1;k<=r.steps.length;k++)map.set(cut+k,used.length+k);const origins=used.map(h=>h<=21602?geometry[h-1]:".guard "+literal(cube[h-21603]));const trace=r.steps.map(([c,h])=>"("+list(c.map(literal))+", "+list(h.map(x=>{if(!map.has(x))throw Error("hint");return map.get(x);})) +")");lines.push("⟨"+list(cube.slice().reverse().map(literal))+", "+list(origins)+", "+list(trace)+"⟩");}chunks.push(lines.join("\n"));}return chunks;
}
// Lift already verified sparse local proof clauses to original CNF RUP consequences; no SAT search.
function liftCover(cnf,lean,tape,existing,modules){
 const assert=(x,m="invalid")=>{if(!x)throw Error(m)};
 const db=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
 const base=db.length;assert(base===21602);
 const geo=new Map();let rows=[];
 for(const [name,m,p] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++)rows.push([`.${name} ${d-1} ${a}`,Array.from({length:m+1},(_,t)=>p*(a+t*d+1))]);
 for(let d=1;d<140;d++)rows.push([`.pair ${d-1}`,[-(279-2*d),-(279-d)]]);
 rows.push([".end277",[-278]],[".end276",[-277]],[".witness",Array.from({length:15},(_,i)=>262+i)]);
 assert(rows.length===base);for(let i=0;i<base;i++){assert(rows[i][1].join(",")===db[i].join(","));geo.set(rows[i][0],i+1);}
 const occ=Array.from({length:557},()=>[]),units=[],keys=new Map(),out=[];
 const key=c=>c.slice().sort((a,b)=>a-b).join(",");
 function idx(i){for(const l of db[i])occ[l+278].push(i);if(db[i].length===1)units.push([db[i][0],i]);keys.set(key(db[i]),i+1);}
 for(let i=0;i<db.length;i++)idx(i);
 function replay(database,c,h){const a=new Set(c.map(l=>-l));assert(a.size===c.length&&!c.some(l=>a.has(l)));for(let j=0;j<h.length;j++){const d=database[h[j]-1];assert(d&&!d.some(l=>a.has(l)),"satisfied hint");const f=d.filter(l=>!a.has(-l));if(!f.length){assert(j===h.length-1);return;}assert(f.length===1,"nonunit hint");a.add(f[0]);}throw Error("missing conflict");}
 for(const [c,h] of tape){replay(db,c,h);db.push(c);idx(db.length-1);}
 const seed=db.length;
 function append(c,h){replay(db,c,h);if(keys.has(key(c)))return keys.get(key(c));out.push([c,h]);db.push(c);idx(db.length-1);return db.length;}
 const trees={};for(const m of lean.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const toks=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(toks.join("")===m[2].replace(/\s/g,""));let pos=0;function parse(){let t=toks[pos++];if(t===".leaf")return null;if(t in trees)return trees[t];assert(t==="("&&toks[pos++]===".split");let v=Number(toks[pos++])+1,y=parse(),n=parse();assert(toks[pos++]===")");return [v,y,n];}trees[m[1]]=parse();assert(pos===toks.length);}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return;}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]]);}walk(trees.historicalTree,[]);assert(guards.length===2191&&new Set(guards.map(g=>g.join(","))).size===2191);
 function prop(g,limit){
  const a=new Int8Array(279),why=new Int32Array(279).fill(-2),q=[];let conflict=-1,head=0;
  function put(l,i){const v=Math.abs(l),s=l>0?1:-1;if(a[v]===s)return;if(a[v]===-s){conflict=i;return;}a[v]=s;why[v]=i;q.push(l);}
  for(const l of g){assert(!a[Math.abs(l)]);put(l,-1);}
  for(const [l,i] of units){if(i>=limit)break;put(l,i);if(conflict>=0)break;}
  while(conflict<0&&head<q.length){const l=q[head++];for(const i of occ[-l+278]){if(i>=limit)break;let free=0,last=0,sat=false;for(const x of db[i]){const v=a[Math.abs(x)]*(x>0?1:-1);if(v===1){sat=true;break;}if(v===0){free++;last=x;}}if(sat||free>1)continue;if(!free){conflict=i;break;}put(last,i);if(conflict>=0)break;}}
  if(conflict<0)return null;
  const used=new Set(),seen=new Set(),h=[];
  function trace(i,implied=0){if(seen.has(i))return;seen.add(i);for(const x of db[i])if(x!==implied){const v=Math.abs(x);assert(a[v]*(x>0?1:-1)===-1,"reason not false");const r=why[v];if(r===-1)used.add(-x);else{assert(r>=0);trace(r,-x);}}h.push(i+1);}
  trace(conflict);const c=[...used].map(x=>-x).sort((a,b)=>a-b);replay(db,c,h);return [c,h];
 }
 const baseline=[],open=[];for(let i=0;i<guards.length;i++){if(prop(guards[i],seed))baseline.push(i);else open.push(i);}
 const parseLits=s=>[...s.matchAll(/\((\d+), (true|false)\)/g)].map(m=>(Number(m[1])+1)*(m[2]==="true"?1:-1));
 const lifted=[],nontrivial=[];
 let inputSteps=0,skippedTautologies=0;
 for(const module of modules){
  const entries=[...module.matchAll(/⟨(\[[^\]]*\]), (\[[^\]]*\]), (\[.*\])⟩/g)];assert(entries.length===5);
  for(const e of entries){
   const g=parseLits(e[1]), local=[], support=[], global=[];
   for(const s of e[2].slice(1,-1).split(", ").reduce((a,x)=>{if(x.endsWith("true)")||x.endsWith("false)"))a[a.length-1]+=", "+x;else a.push(x);return a;},[])){
     if(s.startsWith(".guard ")){const [l]=parseLits(s);assert(g.includes(l));local.push([l]);support.push([l]);global.push(null);}
     else{const id=geo.get(s);assert(id,"unmapped "+s);local.push(db[id-1]);support.push([]);global.push(id);}
   }
   const steps=[...e[3].matchAll(/\(\[([^\]]*)\], \[([^\]]*)\]\)/g)].map(m=>[parseLits(m[1]),m[2]?m[2].split(", ").map(Number):[]]);
   assert(steps.length&&steps.at(-1)[0].length===0);
   const id=guards.findIndex(x=>key(x)===key(g));assert(id>=0);
   const start=out.length;let lastSupport=[];
   for(const [c,h] of steps){
     replay(local,c,h);inputSteps++;
     const dep=[...new Set(h.flatMap(j=>support[j-1]))];assert(dep.every(l=>g.includes(l)));
     const clause=[...new Set([...c,...dep.map(l=>-l)])].sort((x,y)=>x-y);
     let ix=null;
     if(clause.some(l=>clause.includes(-l))){skippedTautologies++;}
     else{
       const a=new Set(clause.map(l=>-l)),hints=[];
       let conflict=false;
       for(const j of h){const r=global[j-1];if(r===null)continue;const d=db[r-1];if(d.some(l=>a.has(l)))continue;const f=d.filter(l=>!a.has(-l));if(f.length===0){hints.push(r);conflict=true;break;}assert(f.length===1,"lifted hint not unit");a.add(f[0]);hints.push(r);}
       assert(conflict,"lifted proof failed");ix=append(clause,hints);
     }
     local.push(c);support.push(dep);global.push(ix);lastSupport=dep;
   }
   assert(lastSupport.length<=g.length);
   lifted.push({id,originalGuard:g.length,support:lastSupport.length,steps:steps.length,added:out.length-start});
   if(lastSupport.length<g.length)nontrivial.push({id,guard:g,support:lastSupport});
  }
 }
 const closed=[];for(const i of open){const proof=prop(guards[i],db.length);if(proof){append(...proof);closed.push({id:i,guard:guards[i],proof});}}
 const saved=db.slice();db.length=base;for(const [c,h] of [...tape,...out]){replay(db,c,h);db.push(c);}assert(saved.length===db.length);
 for(const r of closed){assert(r.proof[0].every(l=>r.guard.includes(-l)));replay(db,...r.proof);}
 const prev=new Set(existing);
 return {base,seed:seed-base,baseline:baseline.length,inputSteps,skippedTautologies,lifted,nontrivial,derived:out.length,newCovered:closed.map(r=>r.id),outsideAccepted:closed.filter(r=>!prev.has(r.id)).map(r=>r.id),closed,steps:out};
}
const fs=require('node:fs'),path=require('node:path');const base=path.resolve(__dirname,'..');const read=f=>fs.readFileSync(path.join(base,f),'utf8'),json=f=>JSON.parse(read(f));const aa=['depth-three-original-certificates.tgz.b64','depth-six-additional-certificates.tgz.b64'].map(f=>decodeArchive(read('frontier/historical-cover/'+f)));if(aa[0].hash!=='0e535cbf310847a1bcf9cd47aadf855c4a9d6490c0b303ca487f7bfca087f0a7'||aa[1].hash!=='e3d60ae51a385e04358bb7e949e8c6e326e00ca8e930b4b92184249e3040cff8')throw Error('archive hash');const records=aa.flatMap(a=>a.records).sort((a,b)=>a.cohort.localeCompare(b.cohort)||a.source_index-b.source_index);if(records.length!==170||new Set(records.map(r=>r.cohort+':'+r.source_index)).size!==170)throw Error('archive count');const tape=['learned-cover-replay','lookahead-cover','multichoice-lookahead','twolevel-lookahead'].flatMap(f=>json('verification/'+f+'.json').steps);console.log(JSON.stringify(liftCover(read('inputs/formula.cnf'),read('frontier/historical-cover/HistoricalCover.lean'),tape,json('verification/composition/accepted-union-v2.json').distinct_certified_terminal_ids,toModules(records))));
