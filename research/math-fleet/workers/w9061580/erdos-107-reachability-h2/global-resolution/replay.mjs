import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';
import {createHash} from 'node:crypto';
import {encode16} from '../formula.mjs';

function createReplay(C, manifest) {
  if (C.vars !== 1925 || C.clauses.length !== 26849) throw Error("Unexpected base dimensions");
  const masks = Array.from({length: C.vars+1}, (_,i) => i ? 1n << BigInt(i-1) : 0n);
  function literal(n) {
    if (!Number.isInteger(n) || !n || Math.abs(n) > C.vars) throw Error("Invalid literal");
    return masks[Math.abs(n)];
  }
  function clause(xs) {
    let pos=0n, neg=0n;
    for(const x of xs) { const b=literal(x); if(x>0) pos|=b; else neg|=b; }
    if(pos & neg) throw Error("Tautological clause");
    return [pos,neg];
  }
  const base=C.clauses.map(clause), global=[], seen=new Set(), names=manifest.parts;
  let rows=0, resolutions=0, weakenings=0, bytes=0, final=false, packets=0, cursor=0;
  let nextPart=0;
  function post(index,data){
    const p=nextPart++; let at=0;
    if(index.part!==p || index.from!==cursor || index.to<cursor || names[p]!=="part-"+p+".json") throw Error("Bad part index");
    cursor=index.to;
    function u8(){if(at>=data.length) throw Error("Unexpected end of packet");return data[at++];}
    function u16(){return u8()+256*u8();}
    for(const item of index.packets){
      const count=base.length+global.length, local=[], end=at+item.bytes;
      if(final || item.base!==count || item.rows < 1 || end>data.length) throw Error("Bad packet header");
      for(let row=0;row<item.rows;row++){
        const n=u8(), k=u8();
        if(!n) throw Error("Missing resolution parent");
        let pos=0n,neg=0n;
        for(let j=0;j<n;j++){
          const id=u16()-1;
          if(id<0 || id>=count+local.length) throw Error("Non-earlier parent");
          const [otherPos,otherNeg]= id<base.length ? base[id] : id<count ? global[id-base.length] : local[id-count];
          if(!j){pos=otherPos;neg=otherNeg;continue;}
          const pivot=(pos & otherNeg) | (neg & otherPos);
          if(!pivot || (pivot & (pivot-1n))) throw Error("Invalid pivot");
          pos=(pos|otherPos)^pivot;
          neg=(neg|otherNeg)^pivot;
          resolutions++;
        }
        for(let j=0;j<k;j++){
          const v=u16(), b=literal(v & 1 ? -(v>>1) : v>>1);
          if(v&1) neg|=b; else pos|=b;
        }
        if(pos & neg) throw Error("Tautological result");
        local.push([pos,neg]);weakenings+=k;
      }
      const [pos,neg]=local[local.length-1], [expPos,expNeg]=clause(item.clause);
      if(at!==end || expPos!==pos || expNeg!==neg) throw Error("Wrong packet conclusion");
      if(item.j===-1){
        if(pos||neg) throw Error("Final clause is nonempty");
        final=true;
      } else {
        if(!Number.isInteger(item.j)||item.j<0||seen.has(item.j)) throw Error("Bad case id");
        seen.add(item.j); global.push([pos,neg]);
      }
      rows+=local.length;packets++;
    }
    if(at!==data.length) throw Error("Trailing proof bytes");
    bytes+=data.length;
  }
  function finish(){
  if(nextPart!==names.length) throw Error("Missing part");
  if(cursor!==manifest.processed || global.length!==manifest.blocked || final!==manifest.finished || (final && cursor!==manifest.cases)) throw Error("Manifest mismatch");
  return {variables:C.vars, originalClauses:base.length, parts:nextPart, packets, caseClauses:global.length, rows, resolutions, weakenedLiterals:weakenings, bytes, emptyClause:final};
  }
  return {post,finish};
}

const root=dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(readFileSync(join(root,'manifest.json'),'utf8'));
const check=createReplay(encode16(),manifest), digest=createHash('sha256');
for(const name of manifest.parts){
  const index=JSON.parse(readFileSync(join(root,name),'utf8'));
  const data=Buffer.concat(index.chunks.map(n=>Buffer.from(readFileSync(join(root,n),'utf8').trim(),'base64')));
  digest.update(data);
  check.post(index,data);
}
const tally=check.finish();
if(!tally.emptyClause) throw Error('Incomplete proof archive');
console.log(JSON.stringify({...tally,sha256:digest.digest('hex')}));
