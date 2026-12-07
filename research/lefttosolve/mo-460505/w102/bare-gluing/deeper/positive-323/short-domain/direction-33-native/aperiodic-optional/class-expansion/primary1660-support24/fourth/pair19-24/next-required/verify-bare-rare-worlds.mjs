import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';

export function replayBare(packet,catalogue,flags,sha256){
  const N=2187,base=new Map([[1,0]]);
  function ensure(p,s){if(!p)throw Error(s);}
  function add(a,b){let n=0;for(let w=1;w<N;w*=3)n+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return n;}
  const opp=x=>add(x,x), sub=(a,b)=>add(a,opp(b)), rep=x=>Math.min(x,opp(x));
  const family=(d,t)=>N*Math.min(d,rep(add(d,t)),rep(sub(d,t)))+t;
  for(const triple of catalogue.specification){
    const points=triple.map((r,j)=>3*catalogue.rows[r].reduce((k,c)=>3*k+c,0)+(catalogue.phases[r]+Number(j===2))%3);
    const total=points.reduce(add,0);
    for(const x of points)for(const y of points)if(x!==y)base.set(rep(sub(x,y)),total);
  }
  ensure(base.size===109&&flags.length===3481*N&&sha256(flags)===packet.bare_physical_sha256,'physical source');
  const bareFacts=new Set([...base].map(([d,t])=>family(d,t)));
  let joins=0;
  for(const r of packet.records){
    const hyp=new Set([...bareFacts,...r.keys]),t=r.proof;
    ensure(r.keys.every((c,i)=>family(Math.floor(c/N),c%N)===c&&(!i||r.keys[i-1]<c)),'canonical signed roots');
    const offset=t.fragment*N, members=new Set;
    ensure(t.fragment>=0&&t.fragment<3481,'fragment');
    for(let x=0;x<N;x++)if(flags[offset+x]===1)members.add(x);
    for(const [x,y,d,total,z]of t.trace){
      ensure(x!==y&&members.has(x)&&members.has(y)&&d===rep(sub(x,y))&&
        hyp.has(family(d,total))&&add(z,add(x,y))===total,'invalid signed join');
      members.add(z);joins++;
    }
    ensure(t.terminal.every(x=>members.has(x)),'terminal membership');
    if(t.reason==='capacity')ensure(new Set(t.terminal).size>=28,'capacity');
    else ensure(t.reason==='exterior'&&t.terminal.length===1&&flags[offset+t.terminal[0]]===2,'exterior point');
  }
  const keycmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const signed=packet.records.map(x=>x.keys).sort(keycmp);
  for(let i=1;i<signed.length;i++)ensure(keycmp(signed[i-1],signed[i])!==0,'duplicate');
  const ascii=signed.map(x=>x.length+' '+x.join(' ')+'\n').join('');
  const textBytes=Uint8Array.from(ascii,c=>c.charCodeAt(0)),hash=sha256(textBytes);
  ensure(hash===packet.canonical_tsv_sha256&&joins===packet.joins,'archive digest');
  return {verified_clauses:signed.length,physical_joins:joins,canonical_tsv_sha256:hash};
}

// Run from the repository root. The geometric inputs are common to all bare certificates.
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const packet=read(process.argv[2]??fileURLToPath(new URL('bare-rare-world-133.json',import.meta.url)));
  const flags=new Uint8Array(3481*2187);
  for(const start of [0,1150,2300,3450]){
    const f=read(path.join("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain",'bare-physical-flags-'+start+'.json'));
    const bytes=inflateSync(Buffer.from(f.flags_zlib_base64,'base64'));flags.set(bytes,start*2187);
  }
  const catalogue=read("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fixed-host-quotient.json").catalogue;
  console.log(JSON.stringify(replayBare(packet,catalogue,flags,b=>createHash('sha256').update(b).digest('hex'))));
}
