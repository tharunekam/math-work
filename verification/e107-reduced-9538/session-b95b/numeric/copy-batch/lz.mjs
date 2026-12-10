// Usage: node lz.mjs all.json [lz.json]. An optional output file contains the
// original records with .packet replaced. Import {packLZ,unpackLZ} for single cases.
import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {deepStrictEqual} from 'node:assert';

export function tokenize(parents) {
  const maps = [], events = [];
  for (let j = 0; j < parents.length; j++) {
    const a = parents[j], n = a.length;
    if (!n || n > 511 || a.some(p => p < 0 || p >= 11264 || !Number.isSafeInteger(p))) throw Error('ID or count');
    const cost = new Uint32Array(n+1), lens = new Uint16Array(n), tags = new Uint16Array(n);
    for (let i=n-1; i>=0; i--) {
      let best = 14 + cost[i+1], len = 1, match = 0, tag = 0;
      for (let d=1; d<=10 && d<=j; d++) {
        const k=maps[j-d].get(a[i]);
        if (k===undefined) continue;
        const b=parents[j-d];
        let l=1;
        while (i+l<n && b[k+l]===a[i+l]) l++;
        if (l>match) { match=l; tag=11264+512*(d-1)+k; }
      }
      for (let l=2; l<=Math.min(9,match); l++) {
        const c=17+cost[i+l];
        if (c<best) { best=c; len=l; }
      }
      cost[i]=best; lens[i]=len; tags[i]=len===1 ? a[i] : tag;
    }
    const pos=new Map(), tokens=[];
    for (let k=0; k<n; k++) pos.set(a[k],k);
    maps.push(pos);
    for (let i=0; i<n; i+=lens[i]) tokens.push([tags[i],lens[i]]);
    events.push(tokens);
  }
  return events;
}

const digit = n => String.fromCharCode(35+n+Number(n>=57));
const value = c => {const n=c.charCodeAt(0); if(n<35||n>126||n===92)throw Error('digit'); return n-35-Number(n>92);};

export function packLZ(parents) {
  let out='', bits=0, buf=0;
  function emit(n) {out+=digit(n%91)+digit(Math.floor(n/91));}
  function put(n,w) {
    if (!Number.isInteger(n)||n<0||n>=2**w) throw Error('width');
    buf+=n*2**bits;bits+=w;
    while(bits>=13){emit(buf%8192);buf=Math.floor(buf/8192);bits-=13;}
  }
  put(parents.length,11);
  for (const event of tokenize(parents)) {
    put(event.length,9);
    for(const [tag,len] of event) {
      put(tag,14);
      if(tag>=11264)put(len-2,3);
    }
  }
  if(bits)emit(buf);
  return out;
}

export function unpackLZ(packet) {
  let offset=0,buf=0,bits=0;
  function take(w) {
    while(bits<w) {
      const n=value(packet[offset])+91*value(packet[offset+1]);offset+=2;
      if(n>=8192) throw Error('group');
      buf+=n*2**bits;bits+=13;
    }
    const n=buf%2**w;buf=Math.floor(buf/2**w);bits-=w;return n;
  }
  const count=take(11), parents=[];
  for(let j=0;j<count;j++) {
    const n=take(9), a=[];
    for(let i=0;i<n;i++) {
      const tag=take(14);
      if(tag<11264)a.push(tag);
      else {
        const q=tag-11264, p=parents[j-1-Math.floor(q/512)], k=q%512, len=2+take(3);
        if(!p || k+len>p.length)throw Error('copy');
        a.push(...p.slice(k,k+len));
      }
    }
    parents.push(a);
  }
  if(offset!==packet.length||buf!==0)throw Error('tail');
  return parents;
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const all=JSON.parse(readFileSync(process.argv[2]??'all.json','utf8'));
  let payload=0;
  for(const c of all) {
    c.packet=packLZ(c.parents);
    deepStrictEqual(unpackLZ(c.packet),c.parents);
    payload+=c.packet.length;
  }
  console.log(JSON.stringify({cases:all.length,payload,case10:all[10]?.packet.length,case373:all[373]?.packet.length}));
  if(process.argv[3])writeFileSync(process.argv[3],JSON.stringify(all),{flag:'wx'});
}
